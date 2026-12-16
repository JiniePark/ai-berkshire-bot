import ast
import importlib.util
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BOT_PATH = ROOT / "global_berkshire_bot.py"


def test_bot_file_exists_and_valid_syntax():
    assert BOT_PATH.exists(), "global_berkshire_bot.py 파일이 루트에 존재해야 합니다."
    source = BOT_PATH.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(BOT_PATH))
    assert len(tree.body) > 0
    has_main_guard = any(
        isinstance(node, ast.If) and "__main__" in ast.unparse(node.test)
        for node in tree.body
    )
    assert has_main_guard, "global_berkshire_bot.py 최하단에 if __name__ == '__main__': 실행 진입점이 반드시 있어야 합니다."


def test_bot_module_importable():
    spec = importlib.util.spec_from_file_location("global_berkshire_bot", BOT_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert any(
        callable(getattr(module, name, None))
        for name in ("main", "run_pipeline", "run_audit")
    ), "실행 가능한 메인 파이프라인 함수(main / run_pipeline / run_audit)가 정의되어 있어야 합니다."
