#!/bin/sh
# Prints the axioms of every theorem that the paper cites (tools/names.txt). With the argument "nanoda" it also has them
# checked, with everything they depend on, by a type checker that is independent of Lean's kernel. Run it after `lake build`.
set -e
D=.check
B=$(lake env lean --print-prefix)/bin
mkdir -p $D
{ echo "import EValues"; echo "import StrictEValueUnitClassification"; sed 's/^/#print axioms /' tools/names.txt; } > $D/names.lean
lake env lean $D/names.lean > $D/axioms.txt
N=$(wc -l < tools/names.txt | tr -d ' ')
M=$(grep -c "depends on axioms\|does not depend on any axioms" $D/axioms.txt || true)
[ "$M" = "$N" ] || { echo "expected $N answers from Lean, got $M"; exit 1; }
BAD=$(tr '\n' ' ' < $D/axioms.txt | sed "s/'[^']*' depends on axioms: \[//g" | tr '],' '\n\n' | sed 's/ //g' | sort -u | grep -v '^$' | grep -vxE 'propext|Classical\.choice|Quot\.sound' | grep -v 'doesnotdependonanyaxioms' || true)
echo "$N theorems and definitions; axioms other than the three standard ones: ${BAD:-none}"
[ -z "$BAD" ]
[ "$1" = nanoda ] || exit 0
lake env "$B/leanexport" EValues StrictEValueUnitClassification -- $(cat tools/names.txt) > $D/paper.export
cat > $D/config.json <<J
{"export_file_path": "$D/paper.export", "use_stdin": false, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true, "num_threads": 4, "nat_extension": true, "string_extension": true,
 "pp_declars": ["EValues.Paper.prime_J0_one"], "pp_to_stdout": true, "print_success_message": true}
J
"$B/nanoda_bin" $D/config.json
rm $D/paper.export
