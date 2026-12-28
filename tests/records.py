"""Check recorded hashes and the consistency of the published review data."""
from pathlib import Path
from hashlib import sha256
import csv
import json

folder=Path(__file__).resolve().parents[1] / "verification"
for line in (folder / "SHA256SUMS").read_text().splitlines():
    digest,name=line.split("  ",1)
    assert sha256((folder/name).read_bytes()).hexdigest()==digest,name

reviews=json.loads((folder/"reviews.json").read_text(encoding="utf8"))
rows=list(csv.DictReader((folder/"sessions.csv").open(encoding="utf8",newline="")))
assert len(reviews)==len(rows)==36
for i,(item,row) in enumerate(zip(reviews,rows),1):
    assert item["number"]==int(row["id"])==i
    assert row["assignment"]==item["category"]
    assert row["exit"]=="0"
    assert row["model"]==item["model"]=="gpt-6.3-astra"
    assert item["effort"]==row["effort"]=="low"
    for field in ("prompt","answer"):
        assert sha256(item[field].encode("utf-8")).hexdigest()==row[field+"_sha256"]
proof_hash=sha256((folder/"Encounter539.lean").read_bytes()).hexdigest()
assert proof_hash in (folder/"Verification.txt").read_text(encoding="utf8")
assert "'Encounter.Earth.result' depends on axioms: [propext, Classical.choice, Quot.sound]" in (folder/"replay.log").read_text(encoding="utf8")
print("PASS 36 numbered reviews, 72 text digests, proof hash, axiom transcript and file checksums.")

