MAKEFLAGS += -r -j$(shell nproc 2>/dev/null || sysctl -n hw.ncpu 2>/dev/null || echo 1)

.SUFFIXES:

.PHONY: default
default: help

#=============================================================================
# get config values

BASE := $(shell if test -f BASE; then cat BASE; fi)
ROOT_PATH := $(shell if test -f ROOT_PATH; then cat ROOT_PATH; fi)
ENCODING := $(shell if test -f ENCODING; then cat ENCODING; fi)
MAPPING := $(shell if test -f MAPPING; then cat MAPPING; fi)
RENAMING := $(shell if test -f RENAMING; then cat RENAMING; fi)
REQUIRING := $(shell if test -f REQUIRING; then cat REQUIRING; fi)
LEANFILES := $(shell if test -f LEANFILES; then cat LEANFILES; fi)
ROCQFILES := $(shell if test -f ROCQFILES; then cat ROCQFILES; fi)

#=============================================================================
# hol2dk command and parameters

MAX_PROOF = 500_000
MAX_ABBREV = 2_000_000

HOL2DK := hol2dk --root-path $(ROOT_PATH)

#=============================================================================
# lambdapi export options

EXPORT_OPTIONS := --encoding $(ENCODING) --mapping $(MAPPING) --renaming $(RENAMING) --requiring "$(REQUIRING)" --use-notations -w -v 0

#=============================================================================
# base files (types, constants and axioms)

BASE_FILES := $(BASE)_types $(BASE)_terms $(BASE)_axioms

#=============================================================================
# big files

BIG_FILES = $(shell for f in `cat BIG_FILES 2> /dev/null | sed -e '/^#/d'`; do if test -f $$f.sti; then echo $$f; fi; done)

.PHONY: echo-big-files
echo-big-files:
	@echo $(BIG_FILES)

.PHONY: find-big-files
find-big-files:
	@if test -f BIG_FILES; then cat BIG_FILES; fi > /tmp/big-files
	@find . -maxdepth 1 -name '*.lp' -size +10M | sed -e 's/^.\///' -e 's/.lp$$//' -e 's/_term_abbrevs//' -e 's/_part_.*$$//' >> /tmp/big-files
	@sort -u /tmp/big-files

#=============================================================================
# possible targets

.PHONY: help
help:
	@echo "usage: make TARGET [VAR=VAL ...]"
	@echo "base targets: split lp lpo"
	@echo "rocq targets: v vo"
	@echo "lean targets: lean olean"
	@echo "cleaning targets: clean-<target> clean-all"
	@echo "variables:"
	@echo "  MAX_PROOF: hol2dk max proof size (default is $(MAX_PROOF))"
	@echo "  MAX_ABBREV: hol2dk max abbrev size (default is $(MAX_ABBREV))"
	@echo "  EXTRA_ROCQ_OPTIONS: additional options for rocq compile"

#=============================================================================
# clean-all

.PHONY: clean-all
clean-all: clean-split clean-lp

#=============================================================================
# split: generate the data files necessary to translate HOL-Light
# proofs to lp. See README.md for more details.

.PHONY: split
split:
	hol2dk split $(BASE)

.PHONY: clean-split
clean-split: rm-sti rm-nbp rm-pos rm-use rm-thp

.PHONY: rm-sti
rm-sti:
	-find . -maxdepth 1 -name '*.sti' -delete

.PHONY: rm-nbp
rm-nbp:
	-find . -maxdepth 1 -name '*.nbp' -a ! -name $(BASE).nbp -delete

.PHONY: rm-pos
rm-pos:
	-find . -maxdepth 1 -name '*.pos' -a ! -name $(BASE).pos -delete

.PHONY: rm-use
rm-use:
	-find . -maxdepth 1 -name '*.use' -a ! -name $(BASE).use -delete

.PHONY: rm-thp
rm-thp:
	-rm -f $(BASE).thp

#=============================================================================
# lp: generate lp files

.PHONY: lp
lp: $(BASE_FILES:%=%.lp) $(BASE)_opam.lp $(BIG_FILES:%=%.max)
	$(MAKE) SET_IDX_FILES=1 SET_STI_FILES=1 lp-proofs
	$(MAKE) SET_MIN_FILES=1 lp-abbrevs
	$(MAKE) $(BASE)_type_abbrevs.lp
	$(MAKE) SET_SED_FILES=1 rename-abbrevs

$(BASE_FILES:%=%.lp) &:
	$(HOL2DK) sig $(BASE).lp

$(BASE)_opam.lp:
	$(HOL2DK) opam $(BASE).lp

$(BASE)_param.lp:
	$(HOL2DK) param $(BASE).lp

#=============================================================================
# max files (for big files only)

%.max: %.siz
	$(HOL2DK) --max-proof-size $(MAX_PROOF) thmsplit $(BASE) $*.lp

%.siz: %.sti
	hol2dk thmsize $(BASE) $*

.PRECIOUS: $(BIG_FILES:%=%.siz)

#=============================================================================
# lp-proofs: generate lp proof files for big and small files

ifeq ($(SET_IDX_FILES),1)
IDX_FILES := $(wildcard *.idx)
endif

ifeq ($(SET_STI_FILES),1)
STI_FILES := $(wildcard *.sti)
endif

.PHONY: lp-proofs
lp-proofs: $(IDX_FILES:%.idx=%.lp) $(STI_FILES:%.sti=%.lp)

# big file parts
%.lp: %.idx
	$(HOL2DK) --max-abbrev-size $(MAX_ABBREV) thmpart $(BASE) $*.lp

# small files
%.lp: %.sti
	$(HOL2DK) theorem $(BASE) $*.lp

#=============================================================================
# lp-abbrevs: generate term abbreviation part files of big files

ifeq ($(SET_MIN_FILES),1)
MIN_FILES := $(wildcard *.min)
endif

.PHONY: lp-abbrevs
lp-abbrevs: $(MIN_FILES:%.min=%.lp)

%.lp: %.min
	$(HOL2DK) abbrev $(BASE) $*.lp

#=============================================================================
# rename-abbrevs: apply f.sed to f.lp to replace a type hash

$(BASE)_type_abbrevs.lp:
	$(HOL2DK) type_abbrevs $(BASE)

ifeq ($(SET_SED_FILES),1)
SED_FILES := $(wildcard *.sed)
endif

.PHONY: rename-abbrevs
rename-abbrevs: $(SED_FILES:%.sed=%.lp.rename-abbrevs)

%.lp.rename-abbrevs: %.lp
	sed -i -f $*.sed $*.lp
	@touch $@

.PHONY: rm-rename-abbrevs
rm-rename-abbrevs:
	-find . -maxdepth 1 -name '*.rename-abbrevs' -delete

#=============================================================================
# lptodo: indicate how many lp files remain to be generated

.PHONY: lptodo
lptodo: votodo
	sed -e 's/\.v$$/.lp/' votodo > lptodo

.PHONY: clean-lptodo
clean-lptodo: lptodo
	xargs -a lptodo rm -f

#=============================================================================
# lpsize: size taken by lp files

.PHONY: lpsize
lpsize:
	find . -maxdepth 1 -name '*.lp' -print0 | du --files0-from=- --total -s -h | tail -1

#=============================================================================
# clean-lp

.PHONY: clean-lp
clean-lp: rm-lp rm-lpo-mk rm-mk rm-min rm-max rm-idx rm-brv rm-brp rm-typ rm-sed rm-lpo rm-siz rm-rename-abbrevs clean-lpo clean-v clean-lean
	-rm -f lpo.mk

.PHONY: rm-lp
rm-lp:
	-find . -maxdepth 1 -name '*.lp' -a ! -name theory_hol.lp -a ! -wholename ./$(MAPPING) -a ! -wholename ./$(RENAMING) -delete

.PHONY: rm-lpo-mk
rm-lpo-mk:
	-find . -maxdepth 1 -name '*.lpo.mk' -delete

.PHONY: rm-mk
rm-mk:
	-rm -f lpo.mk vo.mk

.PHONY: rm-max
rm-max:
	-find . -maxdepth 1 -name '*.max' -delete

.PHONY: rm-idx
rm-idx:
	-find . -maxdepth 1 -name '*.idx' -delete

.PHONY: rm-brv
rm-brv:
	-find . -maxdepth 1 -name '*.brv' -delete

.PHONY: rm-brp
rm-brp:
	-find . -maxdepth 1 -name '*.brp' -delete

.PHONY: rm-min
rm-min:
	-find . -maxdepth 1 -name '*.min' -delete

.PHONY: rm-typ
rm-typ:
	-find . -maxdepth 1 -name '*.typ' -delete

.PHONY: rm-sed
rm-sed:
	-find . -maxdepth 1 -name '*.sed' -delete

.PHONY: rm-siz
rm-siz:
	-find . -maxdepth 1 -name '*.siz' -delete

#=============================================================================
# lpo

ifeq ($(INCLUDE_LPO_MK),1)
include lpo.mk
endif

ifeq ($(SET_LPO_MK_FILES),1)
LPO_MK_FILES := theory_hol.lpo.mk $(wildcard *.lpo.mk)
endif

lpo.mk: $(LPO_MK_FILES)
	-find . -maxdepth 1 -name '*.lpo.mk' | xargs cat > $@

theory_hol.lpo.mk: theory_hol.lp
	echo 'theory_hol.lpo:' > $@

ifeq ($(SET_LP_FILES),1)
LP_FILES := $(shell find . -maxdepth 1 -name '*.lp' -a ! -wholename ./$(MAPPING) -a ! -wholename ./$(RENAMING))
endif

.PHONY: lpo
lpo: $(LP_FILES:%.lp=%.lpo)
ifneq ($(INCLUDE_LPO_MK),1)
	$(MAKE) INCLUDE_LPO_MK=1 SET_LPO_MK_FILES=1 SET_LP_FILES=1 $@
endif

%.lpo: %.lp
	lambdapi check -c -w -v 0 $<

.PHONY: clean-lpo
clean-lpo: rm-lpo

.PHONY: rm-lpo
rm-lpo:
	-find . -maxdepth 1 -name '*.lpo' -delete

#=============================================================================
# v: generation of rocq files

.PHONY: v
v:
	$(MAKE) SET_LP_FILES=1 vfiles
	$(MAKE) merge-spec-vfiles
	$(MAKE) SET_V_FILES=1 rm-empty-vfiles

.PHONY: vfiles
vfiles: $(LP_FILES:%.lp=%.v)

$(BASE)_param.v: $(BASE)_param.lp
	@echo lambdapi export -o stt_rocq $<
	@lambdapi export -o stt_rocq $(EXPORT_OPTIONS) $< | sed -e 's/^\(Require Import .*\)/\1\nRecord HOLTheory := {/' -e '/^Axiom thm_.*/d' -e 's/^Axiom \(.*\)\./  \1;/' > $@
	@echo '}.' >> $@

%.v: %.lp
	@echo lambdapi export -o stt_rocq $<
	@lambdapi export -o stt_rocq $(EXPORT_OPTIONS) --parametrized $< | sed -e "s/^Require Import $(ROOT_PATH)\.theory_hol\./Require Import $(ROOT_PATH).$(BASE)_param./" -e "/^Require Import $(ROOT_PATH)\.$(BASE)_\(types\|terms\|axioms\)/d" > $@

.PHONY: clean-v
clean-v: rm-v clean-vo
	-rm -f vo.mk $(BASE)_spec.v.tmp

.PHONY: rm-v
rm-v:
	-find . -maxdepth 1 -name '*.v' $(ROCQFILES:%=-a ! -wholename ./%) -delete

.PHONY: opam
opam: $(BASE_FILES:%=%.v) $(BASE)_opam.v

.PHONY: param-rocq
param-rocq: $(BASE)_param.v

#=============================================================================
# merge-spec-vfiles

.PHONY: merge-spec-vfiles
merge-spec-vfiles:
	$(MAKE) SET_V_FILES_TO_UPDATE=1 update-vfiles
	$(MAKE) update-vo-mk
	$(MAKE) $(BASE)_spec.v
	$(MAKE) rm-spec-vfiles

ifeq ($(SET_V_FILES_TO_UPDATE),1)
V_FILES_TO_UPDATE := $(shell find . -maxdepth 1 -a -name '*.v' -a ! -name '*_spec.v' -a ! -name '*_term_abbrevs*.v' -a ! -name $(BASE)_types.v -a ! -name $(BASE)_terms.v -a ! -name $(BASE)_axioms.v -a ! -name $(BASE)_type_abbrevs.v $(VOFILES:%.vo=-a ! -name %.v))
endif

.PHONY: update-vfiles
update-vfiles: $(V_FILES_TO_UPDATE:%=%.update)

# f.v.update replaces in f.v all "Require Import *_spec" (except
# modules of the form "*_part_*_spec") by "Require Import
# $(ROOT_PATH).$(BASE)_spec", and remove duplicated lines.
# https://stackoverflow.com/questions/71744922/how-do-i-remove-duplicate-lines-using-sed-without-sorting
%.v.update: %.v
	@echo merge spec files in $*.v
	@sed -i -e 's/^\(Require .*_part_.*_spec\)\.$$/\1_./g' -e "s/^Require .*_spec\.$$/Require Import $(ROOT_PATH).$(BASE)_spec./" -e 's/^\(Require .*_part_.*_spec\)_\.$$/\1./' $*.v
	@sed -i -e '$$!N; /^\(Require .*\)\n\1$$/!P; D' $*.v

# https://www.linuxquestions.org/questions/programming-9/how-to-check-duplicate-word-in-line-with-sed-935605/
.PHONY: update-vo-mk
update-vo-mk: vo.mk
	@echo update vo.mk ...
	@sed -e 's/\([^ ]*_part_[^ ]*_spec\).vo/\1_.vo/g' -e "s/ [^ ]*_spec.vo/ $(BASE)_spec.vo/g" -e 's/_spec_.vo/_spec.vo/g' -e ':a; s/\([^ \.]\+\.vo\) \1/\1/g;ta' vo.mk > new-vo.mk
	@echo "$(BASE)_spec.vo: theory_hol.vo $(BASE)_types.vo $(BASE)_terms.vo" >> new-vo.mk
	@touch -r vo.mk new-vo.mk
	@cp -p new-vo.mk vo.mk
	@rm -f new-vo.mk

$(BASE)_spec.v:
	@echo generate $@ ...
	@echo Require Import $(REQUIRING). > $@.tmp
	@echo Require Import $(ROOT_PATH).theory_hol. >> $@.tmp
	@echo Require Import $(ROOT_PATH).$(BASE)_types. >> $@.tmp
	@echo Require Import $(ROOT_PATH).$(BASE)_terms. >> $@.tmp
	@find . -maxdepth 1 -name '*_spec.v' -a ! -name $@ -a ! -name '*_part_*_spec.v' | xargs cat | sed -e '/^Require /d' -e 's/^Lemma /Axiom /' -e 's/(HOLT : HOLTheory) :/: forall HOLT : HOLTheory,/' -e '/^Proof\./d' >> $@.tmp
	mv -f $@.tmp $@

.PHONY: rm-spec-vfiles
rm-spec-vfiles:
	find . -maxdepth 1 -name '*_spec.v' -a ! -name '*_part_*_spec.v' -a ! -name $(BASE)_spec.v -delete

#=============================================================================
# rm-empty-vfiles

ifeq ($(SET_V_FILES),1)
V_FILES := $(wildcard *.v)
endif

.PHONY: rm-empty-vfiles
rm-empty-vfiles: $(V_FILES:%=%.rm)
	-rm -f theory_hol.v $(BASE)_types.v $(BASE)_terms.v $(BASE)_axioms.v
	@echo update vo.mk ...
	@sed -e "s/ theory_hol.vo/ $(ROCQFILES:%=%o) $(BASE)_param.vo/" -e "s/ $(BASE)_\(types\|terms\|axioms\).vo//" vo.mk > new-vo.mk
	@echo $(BASE)_param.vo: $(ROCQFILES:%=%o) >> new-vo.mk
	@touch -r vo.mk new-vo.mk
	@cp -p new-vo.mk vo.mk
	@-rm -f new-vo.mk

%.v.rm: %.v
	@echo remove empty deps in $<
	@sed -i -e "s/theory_hol/$(BASE)_param/" -e "/^Require Import $(ROOT_PATH)\.$(BASE)_\(types\|terms\|axioms\)\.$$/d" $<

#=============================================================================
# vo: check rocq files

ifeq ($(INCLUDE_VO_MK),1)
include vo.mk
include deps.mk
endif

ifeq ($(INCLUDE_LPO_MK),1)
vo.mk: lpo.mk
	sed -e 's/\.lp/.v/g' -e "s/^theory_hol.vo:/theory_hol.vo: $(ROCQFILES:%=%o) $(BASE)_theory.vo /" lpo.mk > vo.mk
else
vo.mk:
	$(MAKE) INCLUDE_LPO_MK=1 SET_LP_FILES=1 $@
endif

.PHONY: vo
vo: $(V_FILES:%.v=%.vo)
ifeq ($(PROGRESS),1)
	-rm -f .finished
	$(HOL2DK_DIR)/progress &
endif
ifneq ($(INCLUDE_VO_MK),1)
	$(MAKE) INCLUDE_VO_MK=1 SET_V_FILES=1 $@
	@touch .finished
endif

ROCQ_OPTIONS := -R . $(ROOT_PATH) -q -no-glob $(EXTRA_ROCQ_OPTIONS)

%.vo: %.v
	@echo rocq compile $<
	@rocq compile $(ROCQ_OPTIONS) $<

.PHONY: clean-vo
clean-vo: rm-vo rm-glob rm-aux rm-cache

.PHONY: rm-vo
rm-vo:
	-find . -maxdepth 1 -name '*.vo*' -delete

.PHONY: rm-glob
rm-glob:
	-find . -maxdepth 1 -name '*.glob' -delete

.PHONY: rm-aux
rm-aux:
	-find . -maxdepth 1 -name '.*.aux' -delete

.PHONY: rm-cache
rm-cache:
	-rm -f .lia.cache .nia.cache

#=============================================================================
# votodo: indicate how many rocq files remain to be checked

.PHONY: votodo
votodo:
	find . -maxdepth 1 -name '*.v' | sort > /tmp/vfiles
	find . -maxdepth 1 -name '*.vo' | sed -e 's/\.vo$$/.v/' | sort > /tmp/vofiles
	diff /tmp/vofiles /tmp/vfiles | sed -e '/^[^>]/d' -e 's/^> .\///' > votodo
	@export v=`wc -l votodo | sed -e 's/ votodo//'`; export n=`find . -maxdepth 1 -name '*.v' | wc -l`; echo remains $$v/$$n=`expr $${v}00 / $$n`\% 

.PHONY: clean-votodo
clean-votodo: votodo
	xargs -a votodo rm -f

#=============================================================================
# lean: generate lean files

.PHONY: lean
lean:
	$(MAKE) SET_LP_FILES=1 lfiles
	$(MAKE) merge-spec-lfiles
	$(MAKE) SET_L_FILES=1 rm-empty-lfiles
	$(MAKE) opam-lean-attr

.PHONY: lfiles
lfiles: $(ROOT_PATH).lean $(LP_FILES:%.lp=$(ROOT_PATH)/%.lean)
ifneq ($(SET_LP_FILES),1)
	$(MAKE) SET_LP_FILES=1 $@
endif

$(ROOT_PATH).lean:
ifneq ($(SET_STI_FILES),1)
	$(MAKE) SET_STI_FILES=1 $@
else
	@echo generate $@ ...
	@(for f in $(STI_FILES:%.sti=%); do echo "import $(ROOT_PATH).$$f"; done) > $@
endif

$(ROOT_PATH)/%.lean: %.lp
	@echo lambdapi export -o stt_lean $<
	@lambdapi export -o stt_lean $(EXPORT_OPTIONS) --parametrized $< > $@

.PHONY: clean-lean
clean-lean: rm-lean
	-rm -f $(BASE)_spec.lean.tmp

.PHONY: rm-lean
rm-lean:
	-rm -f $(ROOT_PATH).lean
	if test -d $(ROOT_PATH); then find $(ROOT_PATH) -maxdepth 1 -name '*.lean' $(LEANFILES:%=-a ! -wholename $(ROOT_PATH)/%) -delete; fi

.PHONY: param-lean
param-lean: $(ROOT_PATH)/$(BASE)_param.lean

#=============================================================================
# merge-spec-lfiles

merge-spec-lfiles:
	$(MAKE) SET_L_FILES_TO_UPDATE=1 update-lfiles
	$(MAKE) $(ROOT_PATH)/$(BASE)_spec.lean
	$(MAKE) rm-spec-lfiles

ifeq ($(SET_L_FILES_TO_UPDATE),1)
L_FILES_TO_UPDATE := $(shell find $(ROOT_PATH) -maxdepth 1 -a -name '*.lean' -a ! -name '*_spec.lean' -a ! -name '*_term_abbrevs*.lean' -a ! -name $(BASE)_types.lean -a ! -name $(BASE)_terms.lean -a ! -name $(BASE)_axioms.lean -a ! -name $(BASE)_type_abbrevs.lean)
endif

.PHONY: update-lfiles
update-lfiles: $(L_FILES_TO_UPDATE:%=%.update)

# f.lean.update replaces in f.lean all "import *_spec" (except modules
# of the form "*_part_*_spec") by "import $(ROOT_PATH).$(BASE)_spec",
# and remove duplicated lines.
# https://stackoverflow.com/questions/71744922/how-do-i-remove-duplicate-lines-using-sed-without-sorting
%.lean.update: %.lean
	@echo merge spec files in $*.lean
	@sed -i -e 's/^\(import\|open\) \(.*_part_.*_spec\)$$/\1 \2_/g' -e "s/^\(import\|open\) .*_spec$$/\1 $(ROOT_PATH).$(BASE)_spec/" -e 's/^\(import\|open\) \(.*_part_.*_spec\)_$$/\1 \2/' $*.lean
	@sed -i -e '$$!N;/^\(import .*\)\n\1$$/!P;D' $*.lean
	@sed -i -e '$$!N;/^\(open .*\)\n\1$$/!P;D' $*.lean

$(ROOT_PATH)/$(BASE)_spec.lean:
	@echo generate $@ ...
	@echo import $(REQUIRING) > $@.tmp
	@echo import $(ROOT_PATH).theory_hol >> $@.tmp
	@echo import $(ROOT_PATH).$(BASE)_types >> $@.tmp
	@echo import $(ROOT_PATH).$(BASE)_terms >> $@.tmp
	@echo open $(ROOT_PATH).theory_hol >> $@.tmp
	@echo open $(ROOT_PATH).$(BASE)_types >> $@.tmp
	@echo open $(ROOT_PATH).$(BASE)_terms >> $@.tmp
	@echo namespace $(ROOT_PATH).$(BASE)_spec >> $@.tmp
	@find $(ROOT_PATH) -maxdepth 1 -name '*_spec.lean' -a ! -wholename $@ -a ! -name '*_part_*_spec.lean' | xargs cat | sed -e '/^import /d' -e 's/^nonrec theorem /axiom /' -e 's/ := .*//' -e '/^open /d' -e '/^namespace /d' -e '/^$$/d' >> $@.tmp
	mv -f $@.tmp $@

.PHONY: opam-lean-attr
opam-lean-attr:
	@echo update $(ROOT_PATH)/$(BASE)_opam.lean
	@sed -i -e '/^@\[hol_readable HolTheoryInst\]$$/d' -e '/^axiom thm_/i @[hol_readable HolTheoryInst]' $(ROOT_PATH)/$(BASE)_opam.lean

.PHONY: rm-spec-lfiles
rm-spec-lfiles:
	find $(ROOT_PATH) -maxdepth 1 -name '*_spec.lean' -a ! -name '*_part_*_spec.lean' -a ! -name $(BASE)_spec.lean -delete

#=============================================================================
# rm-empty-lfiles

ifeq ($(SET_L_FILES),1)
L_FILES := $(wildcard $(ROOT_PATH)/*.lean)
endif

.PHONY: rm-empty-lfiles
rm-empty-lfiles: $(L_FILES:%=%.rm)
	-rm -f $(ROOT_PATH)/theory_hol.lean $(ROOT_PATH)/$(BASE)_types.lean $(ROOT_PATH)/$(BASE)_terms.lean $(ROOT_PATH)/$(BASE)_axioms.lean

%.lean.rm: %.lean
	@echo remove empty deps in $<
	@sed -i -e "/^\(import\|open\) $(ROOT_PATH)\.theory_hol$$/d" -e "/^\(import\|open\) $(ROOT_PATH)\.$(BASE)_types$$/d" -e "/^\(import\|open\) $(ROOT_PATH)\.$(BASE)_axioms$$/d" $<

#=============================================================================
# olean: check lean files

.PHONY: olean
olean:
	lake update
	lake exe cache get
	lake build
