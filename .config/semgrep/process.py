import os
import subprocess


def controls(source, parse):
    # ruleid: subprocess-shell
    subprocess.run(source, shell=True)
    # ruleid: subprocess-shell
    os.system(source)
    # ok: subprocess-shell
    subprocess.run(["spore-spec", source], check=True)
    # ruleid: python-eval-source
    eval(source)
    # ruleid: python-eval-source
    exec(source)
    # ok: python-eval-source
    parse(source)
