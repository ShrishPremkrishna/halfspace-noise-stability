export SOURCE_DATE_EPOCH = 1798243200
export FORCE_SOURCE_DATE = 1

.PHONY: pdf
pdf:
	mkdir -p build
	cd paper && latexmk -g -pdf -halt-on-error -interaction=nonstopmode -outdir=../build noise.tex
	cp build/noise.pdf paper/noise.pdf

.PHONY: check
check:
	python3 -B check.py
