#! /bin/bash

cd ../tex

pdflatex MathLib-paper.tex

mv MathLib-paper.pdf ../pdf

echo ""
echo "FYI"
echo "file MathLib-paper.pdf is in /doc/pdf"

pdflatex PaperLib-paper.tex

mv PaperLib-paper.pdf ../pdf

echo ""
echo "FYI"
echo "file PaperLib-paper.pdf is in /doc/pdf"

