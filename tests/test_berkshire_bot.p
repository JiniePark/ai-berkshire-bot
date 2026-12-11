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


def test_bot_module_importable():
    spec = importlib.util.spec_from_file_location("global_berkshire_bot", BOT_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    assert hasattr(module, "main") or any(
        callable(getattr(module, attr)) for attr in dir(module) if not attr.startswith("_")
    )
