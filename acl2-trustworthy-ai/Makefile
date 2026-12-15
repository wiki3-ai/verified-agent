# Slide build targets for acl2-trustworthy-ai
#
# Requires Node.js LTS (v22+) and local dev deps:
#   npm install
#
# Usage:
#   make html    -> slides.html
#   make pdf     -> slides.pdf
#   make pptx    -> slides.pptx
#   make all     -> html + pdf
#   make clean   -> remove generated outputs

MARP := npx marp
SRC  := slides.md

# --html lets the autoscale <script> survive; --allow-local-files permits
# local assets. The script runs during export, so dense slides auto-shrink.
MARP_FLAGS := --html --allow-local-files

# Headless Chrome needs --no-sandbox and --disable-dev-shm-usage in containers.
# Marp CLI has no flag for these, so we point it at a wrapper script.
BROWSER := $(CURDIR)/scripts/chrome-wrapper.sh
BROWSER_FLAGS := --browser chrome --browser-path $(BROWSER)

.PHONY: all html pdf pptx clean watch

all: html pdf

html: $(SRC)
	$(MARP) $(SRC) $(MARP_FLAGS) -o slides.html

pdf: $(SRC)
	$(MARP) $(SRC) $(MARP_FLAGS) --pdf --browser chrome --browser-path $(CURDIR)/scripts/chrome-wrapper.sh -o slides.pdf

pptx: $(SRC)
	$(MARP) $(SRC) $(MARP_FLAGS) --pptx --browser chrome --browser-path $(CURDIR)/scripts/chrome-wrapper.sh -o slides.pptx

# Live preview in the browser (auto-reloads on save)
watch: $(SRC)
	$(MARP) $(SRC) $(MARP_FLAGS) --preview

clean:
	rm -f slides.html slides.pdf slides.pptx
