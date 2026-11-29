"""Export five-input target orbits for the optional larger C# census."""
from pathlib import Path
import struct,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
from mux_census import targets
with (here/'five.bin').open('wb') as f:
    for word,group in targets()[1].items(): f.write(struct.pack('<Ii',word,group))
