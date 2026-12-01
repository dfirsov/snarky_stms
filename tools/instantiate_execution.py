"""Assemble the shared EasyCrypt execution stages over the native Schnorr base."""
from pathlib import Path
import sys


def assemble(stages):
    parts = [
        "(* Generated from the execution stages listed in Makefile. *)",
        "require SchnorrSTMSGeneratedStages.",
        "clone include SchnorrSTMSGeneratedStages.",
    ]
    predecessor = "SchnorrSTMSTermination"
    for stage in stages:
        source = stage.read_text()
        header = f"require {predecessor}.\nclone include {predecessor}.\n"
        if source.count(header) != 1:
            raise ValueError(f"{stage} must extend {predecessor}")
        parts.extend([f"(* Source: {stage.name} *)", source.replace(header, "", 1)])
        predecessor = stage.stem
    if predecessor != "SchnorrSTMSExecution":
        raise ValueError("Incomplete execution proof chain")
    return "\n".join(parts)


if __name__ == "__main__":
    output, *stages = map(Path, sys.argv[1:])
    source = assemble(stages)
    output.write_text(source)
