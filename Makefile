PYTHON ?= python3

.PHONY: audit clean

audit:
	$(PYTHON) auditor.py

clean:
	rm -f audit_results.json
	rm -rf __pycache__
