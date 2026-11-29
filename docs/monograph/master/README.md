# Single-file edition

[Contents](../README.md) · [Verification ledger](../verification.md)

> [!NOTE]
> **To read the monograph, use the [chapter pages](../README.md).** GitHub does not preview a Markdown file of this size, so opening the master in the browser shows only a **View raw** link.

[`Levin-MCSP-Master-Monograph.md`](Levin-MCSP-Master-Monograph.md) is the complete monograph in one Markdown file of about 2.8 MB. It is the source from which the chapter pages and the source appendix are generated. It contains

- the narrative of every part, including the full text of the sixteen reports in Part 10,
- the 76 embedded source files, each with its SHA-256 digest, and
- the replay driver that runs the embedded finite checks.

## Download

Open the file and choose **Raw**, or use a checkout of the repository. The replay driver described in [Verification, sources and executable replay](../parts/12-replay-and-sources.md) takes this file as its input.

## Regenerating the pages

~~~sh
python scripts/check_monograph.py --write-reader
~~~

This synchronizes Part 10 with the standalone reports in [`research/reports/`](../../../research/README.md), then rewrites the pages under [`parts/`](../parts/), the four `sources-*.md` pages in this folder and the [contents page](../README.md). Run the script without the flag to confirm that the committed pages match the master. Use `--extract-to PATH` on a fresh directory to write out the embedded source tree with verified file hashes.
