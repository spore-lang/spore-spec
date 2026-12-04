from spore_spec.conformance.verdict import judge
from spore_spec.models import CaseSpec, Implementation, Observation


def test_structure_verdict(benchmark):
    spec = CaseSpec("benchmark", "syntax/structure", (), same=True)
    observed = Observation("benchmark", "syntax", "ok", {"same": True}, "aa", "bb", "test", "1")
    result = benchmark(judge, spec, observed, Implementation("test", "1"))
    assert result.status == "pass"
