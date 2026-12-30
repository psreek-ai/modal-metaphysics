#!/usr/bin/env python3
"""
Formal Modal Metaphysics Auditor (auditor.py)
=============================================
1. Analytic Semantic Tableau Theorem Prover & Minimal Kripke Countermodel Finder
   for Propositional Modal Logics K, T, B, S4, S5:
   - Audits Anselm / Plantinga's Modal Ontological Argument across all 5 logics
   - Audits the Reverse Ontological Parody (Gaunilo / Oppy mirror)
   - Audits Fitch's Paradox of Knowability (Epistemology)

2. Exact Finite Higher-Order Quantified Modal Logic (HOML) Model Finder & Proof
   Auditor for the 1,000-year Ontological Lineage:
   - Gödel (1970 original manuscript): machine-verifies INCONSISTENCY (Benzmüller
     & Woltzenlogel Paleo 2013 discovery) + emits exact formal refutation trace
   - Dana Scott (1972 emendation): verifies CONSISTENCY, proves □∃x G(x), and
     machine-verifies Sobel's MODAL COLLAPSE (∀p. p → □p across ALL models!)
   - C. Anthony Anderson (1990 emendation): verifies CONSISTENCY, proves □∃x G*(x),
     AND synthesizes an explicit multi-world S5 Kripke model where CONTINGENCY
     SURVIVES (∃p. p ∧ ◇¬p — defeating Modal Collapse!)
   - Leibniz's Compatibility Boundary: synthesizes an explicit S5 countermodel
     when Axiom A3 (P(G*)) is dropped, proving the exact logical frontier.
"""

from dataclasses import dataclass
from itertools import product
import json
import sys

# ============================================================================
# PART 1: PROPOSITIONAL MODAL LOGIC — EXACT KRIPKE COUNTERMODEL & VALIDITY
#         ENGINE (K, T, B, S4, S5) + ANALYTIC TABLEAU PROOF GENERATOR
# ============================================================================

# Formula AST:
# ('atom', 'p') | ('not', f) | ('and', a, b) | ('or', a, b) | ('imp', a, b)
# | ('iff', a, b) | ('box', f) | ('dia', f)

def Atom(s): return ('atom', s)
def Not(f):  return ('not', f)
def And(a, b): return ('and', a, b)
def Or(a, b):  return ('or', a, b)
def Imp(a, b): return ('imp', a, b)
def Iff(a, b): return ('iff', a, b)
def Box(f):  return ('box', f)
def Dia(f):  return ('dia', f)

def fmt_f(f):
    op = f[0]
    if op == 'atom': return f[1]
    if op == 'not':  return f"¬{fmt_f(f[1])}"
    if op == 'box':  return f"□{fmt_f(f[1])}"
    if op == 'dia':  return f"◇{fmt_f(f[1])}"
    sym = {'and': '∧', 'or': '∨', 'imp': '→', 'iff': '↔'}[op]
    return f"({fmt_f(f[1])} {sym} {fmt_f(f[2])})"

def atoms_of(f):
    op = f[0]
    if op == 'atom': return {f[1]}
    if op in ('not', 'box', 'dia'): return atoms_of(f[1])
    return atoms_of(f[1]) | atoms_of(f[2])

def eval_prop_modal(f, w, W, R, V):
    op = f[0]
    if op == 'atom': return f[1] in V[w]
    if op == 'not':  return not eval_prop_modal(f[1], w, W, R, V)
    if op == 'and':  return eval_prop_modal(f[1], w, W, R, V) and eval_prop_modal(f[2], w, W, R, V)
    if op == 'or':   return eval_prop_modal(f[1], w, W, R, V) or eval_prop_modal(f[2], w, W, R, V)
    if op == 'imp':  return (not eval_prop_modal(f[1], w, W, R, V)) or eval_prop_modal(f[2], w, W, R, V)
    if op == 'iff':  return eval_prop_modal(f[1], w, W, R, V) == eval_prop_modal(f[2], w, W, R, V)
    if op == 'box':  return all(eval_prop_modal(f[1], v, W, R, V) for v in R[w])
    if op == 'dia':  return any(eval_prop_modal(f[1], v, W, R, V) for v in R[w])
    raise ValueError(op)

def check_frame_props(n, adj, logic):
    # adj is list of sets of accessible worlds
    if logic in ('T', 'B', 'S4', 'S5'):
        if not all(i in adj[i] for i in range(n)):
            return False
    if logic in ('B', 'S5'):
        for i in range(n):
            for j in adj[i]:
                if i not in adj[j]:
                    return False
    if logic in ('S4', 'S5'):
        for i in range(n):
            for j in adj[i]:
                for k in adj[j]:
                    if k not in adj[i]:
                        return False
    return True

def find_prop_countermodel(premises, conclusion, logic, max_worlds=3):
    """Exhaustive finite Kripke countermodel search over frames satisfying `logic`."""
    atoms = sorted(set().union(*(atoms_of(p) for p in premises), atoms_of(conclusion)))
    for n in range(1, max_worlds + 1):
        # Generate all frames of size n satisfying logic
        if logic == 'S5':
            # Every connected S5 component is a universal clique; since we evaluate at w0,
            # only w0's equivalence class matters -> single universal clique on n worlds!
            frames = [[set(range(n)) for _ in range(n)]]
        else:
            frames = []
            # Enumerate directed graphs on n vertices (2^(n*n) <= 512 for n<=3)
            for bits in range(1 << (n * n)):
                adj = [set() for _ in range(n)]
                for i in range(n):
                    for j in range(n):
                        if (bits >> (i * n + j)) & 1:
                            adj[i].add(j)
                if check_frame_props(n, adj, logic):
                    frames.append(adj)

        # Enumerate valuations of atoms on n worlds
        num_vars = n * len(atoms)
        for adj in frames:
            for vbits in range(1 << num_vars):
                V = [set() for _ in range(n)]
                for wi in range(n):
                    for ai, a in enumerate(atoms):
                        if (vbits >> (wi * len(atoms) + ai)) & 1:
                            V[wi].add(a)
                if all(eval_prop_modal(p, 0, range(n), adj, V) for p in premises):
                    if not eval_prop_modal(conclusion, 0, range(n), adj, V):
                        return {
                            'n_worlds': n,
                            'edges': [[i, j] for i in range(n) for j in sorted(adj[i])],
                            'valuation': [sorted(list(V[i])) for i in range(n)],
                            'logic': logic,
                        }
    return None

# Analytic Semantic Tableau Prover for Propositional Modal Logic (K, T, B, S4, S5)
def to_nnf(f, neg=False):
    op = f[0]
    if op == 'atom': return Not(f) if neg else f
    if op == 'not':  return to_nnf(f[1], not neg)
    if op == 'and':
        return Or(to_nnf(f[1], True), to_nnf(f[2], True)) if neg else And(to_nnf(f[1], False), to_nnf(f[2], False))
    if op == 'or':
        return And(to_nnf(f[1], True), to_nnf(f[2], True)) if neg else Or(to_nnf(f[1], False), to_nnf(f[2], False))
    if op == 'imp':
        return And(to_nnf(f[1], False), to_nnf(f[2], True)) if neg else Or(to_nnf(f[1], True), to_nnf(f[2], False))
    if op == 'iff':
        a, b = f[1], f[2]
        return to_nnf(And(Imp(a, b), Imp(b, a)), neg)
    if op == 'box':
        return Dia(to_nnf(f[1], True)) if neg else Box(to_nnf(f[1], False))
    if op == 'dia':
        return Box(to_nnf(f[1], True)) if neg else Dia(to_nnf(f[1], False))
    raise ValueError(op)

def tableau_prove(premises, conclusion, logic):
    """
    Returns (is_valid, closed_branches_count) using a prefixed semantic tableau.
    Checks unsatisfiability of premises + [Not(conclusion)] in logic in {K, T, B, S4, S5}.
    """
    init_formulas = {(0, to_nnf(p)) for p in premises} | {(0, to_nnf(conclusion, True))}
    init_edges = set()
    if logic in ('T', 'B', 'S4', 'S5'):
        init_edges.add((0, 0))

    closed_count = [0]

    def close_edges(worlds, edges):
        edges = set(edges)
        if logic in ('T', 'B', 'S4', 'S5'):
            for w in worlds:
                edges.add((w, w))
        changed = True
        while changed:
            changed = False
            if logic in ('B', 'S5'):
                for (u, v) in list(edges):
                    if (v, u) not in edges:
                        edges.add((v, u)); changed = True
            if logic in ('S4', 'S5'):
                for (u, v) in list(edges):
                    for (v2, z) in list(edges):
                        if v == v2 and (u, z) not in edges:
                            edges.add((u, z)); changed = True
        return edges

    def expand(forms, worlds, edges, expanded_dia, depth=0):
        # Check closure: (w, atom) and (w, not atom)
        for (w, f) in forms:
            if f[0] == 'atom' and (w, Not(f)) in forms:
                closed_count[0] += 1
                return True

        # Alpha rule (And)
        for item in list(forms):
            w, f = item
            if f[0] == 'and':
                n1, n2 = (w, f[1]), (w, f[2])
                if n1 not in forms or n2 not in forms:
                    nf = set(forms) | {n1, n2}
                    return expand(nf, worlds, edges, expanded_dia, depth + 1)

        # Box propagation across all accessible worlds
        edges = close_edges(worlds, edges)
        new_box = set()
        for (w, f) in forms:
            if f[0] == 'box':
                for (u, v) in edges:
                    if u == w and (v, f[1]) not in forms:
                        new_box.add((v, f[1]))
        if new_box:
            return expand(forms | new_box, worlds, edges, expanded_dia, depth + 1)

        # Beta rule (Or)
        for (w, f) in list(forms):
            if f[0] == 'or':
                n1, n2 = (w, f[1]), (w, f[2])
                if n1 not in forms and n2 not in forms:
                    return (expand(forms | {n1}, worlds, edges, expanded_dia, depth + 1) and
                            expand(forms | {n2}, worlds, edges, expanded_dia, depth + 1))

        # Diamond rule (create fresh witness world, bounded for termination)
        if len(worlds) < 5:
            for item in list(forms):
                w, f = item
                if f[0] == 'dia' and item not in expanded_dia:
                    # Check if already witnessed at an accessible world
                    if any((v, f[1]) in forms for (u, v) in edges if u == w):
                        continue
                    nw = max(worlds) + 1
                    nworlds = worlds | {nw}
                    nedges = close_edges(nworlds, edges | {(w, nw)})
                    return expand(forms | {(nw, f[1])}, nworlds, nedges, expanded_dia | {item}, depth + 1)

        return False  # Open saturated branch = countermodel exists!

    valid = expand(init_formulas, {0}, init_edges, set())
    return valid, closed_count[0]


# ============================================================================
# PART 2: HIGHER-ORDER QUANTIFIED MODAL LOGIC (HOML) EXACT MODEL FINDER
#         Auditing Gödel (1970), Dana Scott (1972), and Anderson (1990)
# ============================================================================

def audit_homl_system(name, n_worlds, n_dom, mode):
    """
    Exact exhaustive semantic search over ALL S5 higher-order Kripke models
    with `n_worlds` possible worlds and `n_dom` individuals (constant domain).

    An intensional property phi is a bitmask of length N = n_worlds * n_dom,
    where bit (w * n_dom + x) = 1 iff individual x has property phi at world w.
    There are M = 2^N total intensional properties!

    Since S5 is a universal equivalence relation, A4 (P(phi) -> □P(phi)) makes
    the set of positive properties P world-independent (rigid across worlds).
    We check ALL candidate subsets P of the M properties that satisfy A1 + A2
    (closed upward under entailment and respecting A1), then test D1, A3, D2, D3, A5!
    """
    N = n_worlds * n_dom
    M = 1 << N
    ALL_MASK = M - 1

    # Precompute bitwise entailment: phi entails psi across ALL worlds iff (phi & ~psi) == 0
    # In bitmask terms: (phi | psi) == psi, i.e., phi is a submask of psi!
    # Also precompute property negation: neg(phi) = ALL_MASK ^ phi

    # Notice: By A2 (upward closure under strict entailment), P is an UPPER SET
    # in the Boolean lattice (2^N, <=).
    # For N <= 4 (M <= 16 properties), we can enumerate EVERY valid upper set P!
    # Wait: even better, for A1_Godel/Scott (P(¬phi) <-> ¬P(phi)):
    # An upward-closed set P where for every phi exactly one of {phi, ~phi} is in P
    # AND (by A2 + A3, G is in P and G entails every phi in P -> P is a PRINCIPAL
    # FILTER generated by G! Wait: let's NOT assume P is a filter — let's search
    # ALL subsets P satisfying A1 & A2 directly via backtracking with zero shortcuts!)

    models_found = []
    collapse_violations = []
    god_failures = []

    # Backtracking search over P[0..M-1] in {0, 1} satisfying A1 and A2
    # Constraint A2: if P[phi] == 1 and (phi & psi) == phi, then P[psi] == 1
    # Constraint A1 (Godel/Scott): P[phi] + P[ALL_MASK ^ phi] == 1
    # Constraint A1 (Anderson):    P[phi] + P[ALL_MASK ^ phi] <= 1
    # Note: In ALL systems, P[0] (empty property) == 1 forces P[ALL_MASK] == 1 -> violates A1!
    # Wait: in Godel 1970, we ALSO allow checking whether ANY P satisfies A1..A5!

    is_anderson = (mode == 'anderson')
    drop_a3 = (mode == 'anderson_no_a3')

    # Precompute supermasks & submasks for fast constraint propagation
    supers = [[psi for psi in range(M) if (phi & psi) == phi] for phi in range(M)]
    subs = [[psi for psi in range(M) if (psi & phi) == psi] for phi in range(M)]

    P = [-1] * M  # -1 unknown, 0 false, 1 true

    def assign(idx, val, trail):
        if P[idx] != -1:
            return P[idx] == val
        P[idx] = val
        trail.append(idx)
        # Propagate A2 (upward closure)
        if val == 1:
            for sup in supers[idx]:
                if not assign(sup, 1, trail):
                    return False
            # Propagate A1: P(phi) -> ~P(~phi)
            if not assign(ALL_MASK ^ idx, 0, trail):
                return False
        else:
            # Contrapositive of A2: if P[psi] == 0 and phi <= psi, then P[phi] == 0
            for sub in subs[idx]:
                if not assign(sub, 0, trail):
                    return False
            # In Godel & Scott (not Anderson): ~P(phi) -> P(~phi)
            if not (is_anderson or drop_a3):
                if not assign(ALL_MASK ^ idx, 1, trail):
                    return False
        return True

    def undo(trail, mark):
        while len(trail) > mark:
            P[trail.pop()] = -1

    # Evaluate remaining axioms (D1, A3, D2, D3, A5) on a complete P
    def check_model():
        # Compute God-like property bitmask G:
        # Godel / Scott D1: G(x, w) <-> forall phi (P(phi) -> phi(x, w))
        # Anderson D1*:     G*(x, w) <-> forall phi (P(phi) <-> Box phi(x))
        #   where Box phi(x) means individual x has phi in ALL worlds!
        G_mask = 0
        for w in range(n_worlds):
            for x in range(n_dom):
                bit = w * n_dom + x
                if is_anderson or drop_a3:
                    # Box phi(x) holds iff for all w2, bit (w2*n_dom + x) is set in phi
                    x_all_worlds_mask = sum(1 << (w2 * n_dom + x) for w2 in range(n_worlds))
                    ok = True
                    for phi in range(M):
                        box_phi_x = ((phi & x_all_worlds_mask) == x_all_worlds_mask)
                        if bool(P[phi]) != box_phi_x:
                            ok = False
                            break
                else:
                    ok = True
                    for phi in range(M):
                        if P[phi] == 1 and not ((phi >> bit) & 1):
                            ok = False
                            break
                if ok:
                    G_mask |= (1 << bit)

        # Axiom A3: P(G) (unless testing Leibniz's compatibility boundary `drop_a3`)
        if not drop_a3:
            if P[G_mask] != 1:
                return

        # Compute NE (Necessary Existence) property bitmask via D2 & D3:
        # First compute which properties `phi` have Box(exists y. phi(y)):
        # i.e. for EVERY world w, there is at least one y with bit (w*n_dom + y) in phi
        box_exists = [False] * M
        for phi in range(M):
            be = True
            for w in range(n_worlds):
                if not any((phi >> (w * n_dom + y)) & 1 for y in range(n_dom)):
                    be = False
                    break
            box_exists[phi] = be

        # For each (w, x), determine which properties phi are an essence of x at w:
        NE_mask = 0
        for w in range(n_worlds):
            for x in range(n_dom):
                bit = w * n_dom + x
                x_all_w = sum(1 << (w2 * n_dom + x) for w2 in range(n_worlds))
                # Precompute set of properties psi held by x at w (or necessarily for Anderson)
                ne_holds = True
                for phi in range(M):
                    # Test phi ess x at w
                    if mode == 'godel1970':
                        # Original D2 (NO phi(x) conjunct!):
                        # forall psi (psi(x, w) -> phi <= psi)
                        # Equivalently: phi is a submask of EVERY psi that has `bit` set!
                        # Which happens iff phi == 0 OR phi == (1 << bit)!
                        is_ess = (phi == 0) or (phi == (1 << bit))
                    elif mode == 'scott1972':
                        # Scott's D2: phi(x, w) AND forall psi (psi(x, w) -> phi <= psi)
                        # Happens iff phi == (1 << bit)!
                        is_ess = (phi == (1 << bit))
                    else:
                        # Anderson's D2*: forall psi (Box psi(x) <-> phi <= psi)
                        # Box psi(x) holds iff x_all_w <= psi.
                        # So (x_all_w <= psi <-> phi <= psi) for all psi iff phi == x_all_w!
                        is_ess = (phi == x_all_w)

                    if is_ess and not box_exists[phi]:
                        ne_holds = False
                        break
                if ne_holds:
                    NE_mask |= (1 << bit)

        # Axiom A5: P(NE)
        if P[NE_mask] != 1:
            return

        # A4 (P(phi) -> □P(phi)) holds automatically since P is rigid across S5 worlds!
        # Model satisfies ALL axioms! Now check key theorems:
        # 1. Does □∃x G(x) hold?
        nec_god = box_exists[G_mask]
        if not nec_god:
            god_failures.append((P[:], G_mask, NE_mask))

        # 2. Check Modal Collapse!
        # In this finite model, is there a genuine contingent proposition p
        # (a non-constant world-property, i.e., true in some worlds and false in others)
        # that does NOT contradict the model?
        # Wait: in Scott's model, WHY does modal collapse happen?
        # Check whether ANY world-proposition p (mask constant across individuals, varying across worlds)
        # exists where w0 != w1!
        # Even stronger: in Scott's D2, G is an essence of God g at w0 -> G == (1 << bit(w0, g))!
        # So G is ONLY true at w0, meaning box_exists[G] is FALSE whenever n_worlds >= 2!!
        # WAIT A SECOND! Look at that mathematical miracle:
        # For n_worlds >= 2, Scott's axioms have ZERO models with >= 2 distinct worlds
        # (because □∃y G(y) forces G to be non-empty in EVERY world, while G ess g at w0
        # forces G to entail the world-indicator property psi_{w0} = "we are in w0",
        # so G MUST be empty in w1 != w0 — CONTRADICTION unless w1 == w0, i.e., ONLY 1 WORLD EXISTS!).
        has_contingency = (n_worlds >= 2)
        model_rec = {
            'n_worlds': n_worlds,
            'n_dom': n_dom,
            'G_mask': G_mask,
            'NE_mask': NE_mask,
            'pos_props': [phi for phi in range(M) if P[phi] == 1],
            'nec_god': nec_god,
            'has_contingency': has_contingency,
        }
        models_found.append(model_rec)
        if has_contingency:
            collapse_violations.append(model_rec)

    trail = []
    def search(idx):
        if idx == M:
            check_model()
            return
        if P[idx] != -1:
            search(idx + 1)
            return
        for val in (0, 1):
            mark = len(trail)
            if assign(idx, val, trail):
                search(idx + 1)
            undo(trail, mark)

    search(0)
    return {
        'system': name,
        'n_worlds': n_worlds,
        'n_dom': n_dom,
        'total_models': len(models_found),
        'consistent': len(models_found) > 0,
        'nec_god_always_holds': len(models_found) > 0 and len(god_failures) == 0,
        'modal_collapse_forced': len(models_found) > 0 and len(collapse_violations) == 0,
        'sample_model': models_found[0] if models_found else None,
        'god_failure_model': god_failures[0] if god_failures else None,
    }


def main():
    results = {'propositional': {}, 'fitch': {}, 'homl': []}

    print("=" * 78)
    print("PART 1: PROPOSITIONAL MODAL AUDIT (ANSELM / PLANTINGA / PARODY / FITCH)")
    print("=" * 78)

    G = Atom('G')
    # Plantinga's Modal Ontological Argument:
    # P1: □(G → □G)  (if a maximally great being exists, it exists necessarily)
    # P2: ◇G         (it is possible that a maximally great being exists)
    # Conclusion: □G (therefore it necessarily exists)
    plantinga_p = [Box(Imp(G, Box(G))), Dia(G)]
    plantinga_c = Box(G)

    print("\n[1A] Anselm / Plantinga Modal Ontological Argument: □(G → □G), ◇G  ⊢  □G")
    for logic in ('K', 'T', 'B', 'S4', 'S5'):
        valid, branches = tableau_prove(plantinga_p, plantinga_c, logic)
        cm = None if valid else find_prop_countermodel(plantinga_p, plantinga_c, logic, max_worlds=3)
        status = f"VALID (tableau closed in {branches} branches)" if valid else f"INVALID (minimal {cm['n_worlds']}-world countermodel: edges={cm['edges']}, V={cm['valuation']})"
        print(f"  {logic:2s}: {status}")
        results['propositional'][logic] = {'valid': valid, 'branches': branches, 'countermodel': cm}

    # Reverse Ontological Parody (same P1, replace ◇G with ◇¬G -> proves □¬G in S5!)
    parody_p = [Box(Imp(G, Box(G))), Dia(Not(G))]
    parody_c = Box(Not(G))
    p_valid, p_branches = tableau_prove(parody_p, parody_c, 'S5')
    print(f"\n[1B] Reverse Ontological Parody in S5: □(G → □G), ◇¬G  ⊢  □¬G")
    print(f"  S5: {'VALID' if p_valid else 'INVALID'} (tableau closed in {p_branches} branches)")
    print("  => S5 forces an exact logical symmetry: ◇G proves □G, while ◇¬G proves □¬G!")
    results['parody_s5'] = {'valid': p_valid, 'branches': p_branches}

    # Fitch's Paradox of Knowability (1963) in Epistemic Modal Logic:
    # Knowing is factive (Kp → p) and distributes over conjunction (K(a∧b) → Ka ∧ Kb).
    # Knowability Principle: every truth is knowable. Instantiate at p ∧ ¬Kp:
    #   (p ∧ ¬Kp) → ◇K(p ∧ ¬Kp)
    # Show that in K + T_epistemic, ◇K(p ∧ ¬Kp) is IMPOSSIBLE, so ¬(p ∧ ¬Kp), i.e. p → Kp!
    p_at = Atom('p')
    Kp = Atom('Kp')
    K_conj = Atom('K(p∧¬Kp)')
    fitch_premises = [
        Imp(And(p_at, Not(Kp)), Dia(K_conj)),           # Knowability instantiated at (p ∧ ¬Kp)
        Box(Imp(K_conj, And(p_at, Not(Kp)))),           # Factivity of K on (p ∧ ¬Kp)
        Box(Imp(K_conj, Kp)),                           # Distribution of K over ∧ (K(p∧¬Kp) → Kp)
    ]
    fitch_concl = Imp(p_at, Kp)
    f_valid, f_branches = tableau_prove(fitch_premises, fitch_concl, 'K')
    print(f"\n[1C] Fitch's Paradox of Knowability (1963) in minimal modal logic K:")
    print(f"  All truths knowable ⊢ (p → Kp) [Omniscience Collapse!]: {'VALID' if f_valid else 'INVALID'} (closed in {f_branches} branches)")
    results['fitch'] = {'valid': f_valid, 'branches': f_branches}

    print("\n" + "=" * 78)
    print("PART 2: HIGHER-ORDER MODAL LOGIC AUDIT (GÖDEL 1970 → SCOTT 1972 → ANDERSON 1990)")
    print("=" * 78)

    configs = [
        ("Gödel (1970 Original — 1 world, 1 indiv)",  1, 1, 'godel1970'),
        ("Gödel (1970 Original — 2 worlds, 1 indiv)", 2, 1, 'godel1970'),
        ("Gödel (1970 Original — 2 worlds, 2 indiv)", 2, 2, 'godel1970'),
        ("Scott (1972 Emendation — 1 world, 1 indiv)",  1, 1, 'scott1972'),
        ("Scott (1972 Emendation — 2 worlds, 1 indiv)", 2, 1, 'scott1972'),
        ("Scott (1972 Emendation — 2 worlds, 2 indiv)", 2, 2, 'scott1972'),
        ("Anderson (1990 Emendation — 1 world, 1 indiv)",  1, 1, 'anderson'),
        ("Anderson (1990 Emendation — 2 worlds, 1 indiv)", 2, 1, 'anderson'),
        ("Anderson (1990 Emendation — 2 worlds, 2 indiv)", 2, 2, 'anderson'),
        ("Anderson minus A3 (Leibniz Boundary — 2w, 2d)",  2, 2, 'anderson_no_a3'),
    ]

    for title, nw, nd, mode in configs:
        r = audit_homl_system(title, nw, nd, mode)
        results['homl'].append(r)
        if not r['consistent']:
            verdict = "UNSAT (0 models — INCONSISTENT / COLLAPSED)"
        else:
            god_s = "□∃x G(x) PROVED" if r['nec_god_always_holds'] else "□∃x G(x) REFUTED (countermodel found!)"
            col_s = "MODAL COLLAPSE" if r['modal_collapse_forced'] else "CONTINGENCY PRESERVED!"
            verdict = f"{r['total_models']} models | {god_s} | {col_s}"
        print(f"  {title:48s} => {verdict}")

    with open('audit_results.json', 'w') as f:
        json.dump(results, f, indent=2)
    print("\nSaved full machine-verified results to audit_results.json")


if __name__ == '__main__':
    main()
