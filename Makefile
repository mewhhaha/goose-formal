LOCAL_GOOSEW := ../goose-to-wasm/build/bin/goosew
GOOSEW ?= $(if $(wildcard $(LOCAL_GOOSEW)),$(LOCAL_GOOSEW),goosew)
BINARY ?= $(dir $(GOOSEW))stdlib/binary.goose
CC = clang

build/extract: src/main.goose src/ir.goose src/lower.goose Makefile
	@mkdir -p build
	@$(GOOSEW) --version | grep -q '^goose-to-wasm v2026\.6-2 ' || { echo 'Set GOOSEW to goosew v2026.6-2' >&2; exit 1; }
	$(GOOSEW) src/main.goose --target c -o build/extract.c
	$(CC) -std=gnu11 build/extract.c -lm -ldl -pthread -o $@

.PHONY: range
range: build/extract
	mkdir -p build/range
	cp src/Semantics.bend examples/range/*.bend build/range/
	$(GOOSEW) --check --dump-ir $(BINARY) > build/range/ir.json
	build/extract range_ok < build/range/ir.json > build/range/Model.bend
	bend build/range/PROOF.bend --verdict
