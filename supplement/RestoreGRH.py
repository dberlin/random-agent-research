"""Windows restore for the pinned GRH dependency (upstream uses Unix resource and elan)."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import file_digest
import json
from pathlib import Path
import runpy
import subprocess


project = Path(__file__).resolve().parent
root = project / '.lake/packages/GRH'
cache = root / '.lake/cache'
leantar = project / '.toolchain/lean-4.35.0-windows/bin/leantar.exe'
pin = '2d39be8e0f21c2e58b067f6e70e6d21dc63a4c99'
manifest_sha = '5882e439e53c460488591236a792cab4c203ab726ef8a0360e6b72ffdbaf680c'


def restore():
    if subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root, text=True).strip() != pin:
        raise ValueError('Expected the pinned readable GRH revision')
    client = runpy.run_path(str(root / 'scripts/ci-cache-get.py'))
    identity = client['current_identity'](root)
    record = client['find_record'](identity)
    if record is None:
        raise ValueError('No exact cache for these build inputs')
    if record['module_manifest_sha256'] != manifest_sha:
        raise ValueError('Unexpected GRH cache manifest')
    _, hashes, modules = client['validated_blobs'](record, identity, client['fetch'])
    print(f"Restoring {len(modules)} modules from manifest {record['module_manifest_sha256']}", flush=True)
    archives = cache / 'artifacts'
    archives.mkdir(exist_ok=True, parents=True)

    def obtain(name):
        target = archives / name
        if target.exists():
            with target.open('rb') as data:
                if file_digest(data, 'sha256').hexdigest() == hashes[name]:
                    return
        blob = client['fetch'](f"artifacts/{client['SCOPE']}/{name[:-5]}.art", 128 << 20)
        if blob is None or client['digest'](blob) != hashes[name]:
            raise ValueError(f'Missing or corrupt archive {name}')
        target.write_bytes(blob)

    with ThreadPoolExecutor(16) as pool:
        for i, _ in enumerate(pool.map(obtain, hashes), 1):
            if i % 100 == 0:
                print(f'Checked {i} archives', flush=True)
    if client['current_identity'](root) != identity:
        raise ValueError('Proof dependency changed during restore')
    jobs = client['unpack_jobs'](root, cache, modules)
    for directory in {base for job in jobs for base in job['base']}:
        Path(directory).mkdir(exist_ok=True, parents=True)
    client['clear_output_hashes'](root, modules)
    subprocess.run([leantar, '--jobs', '12', '-f', '-x', '-j', '-'], input=json.dumps(jobs),
                   text=True, cwd=root, check=True)


if __name__ == '__main__':
    restore()
