#! /bin/bash

cd ../pdf

rm MathLib-paper.pdf
rm PaperLib-paper.pdf

echo ""
echo "FYI"
echo "removed MathLib-paper.pdf from /doc/pdf"
echo "removed PaperLib-paper.pdf from /doc/pdf"

cd ../tex

rm *-paper.aux
rm *-paper.log
rm *-paper.out

echo "removed .aux .log and .out files from /doc/tex"

