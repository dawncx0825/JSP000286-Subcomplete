"""Optional shallow bootstrap of the exact git revisions in the Lake manifest."""
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent


def checkout(package):
    target = ROOT / ".lake" / "packages" / package["name"]
    revision = package["rev"]
    target.mkdir(parents=True, exist_ok=False)

    def git(*args):
        return subprocess.check_output(["git", "-C", str(target), *args], text=True)

    git("init", "--quiet")
    git("remote", "add", "origin", package["url"])
    git("fetch", "--depth=1", "--quiet", "origin", revision)
    git("checkout", "--quiet", "--detach", revision)
    if git("rev-parse", "HEAD").strip() != revision:
        raise RuntimeError(f"Unexpected revision in {target}")
    print(package["name"], revision, flush=True)


if __name__ == "__main__":
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    if (ROOT / ".lake" / "packages").exists():
        raise SystemExit("Run this optional step only in a fresh checkout.")
    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(checkout, packages))
