# MobiusGyrovector

Lean4 と Mathlib4 を用いた **Möbius Gyrovector Space** の形式化プロジェクト．

## 📋 目次

- [概要](#概要)
- [前提条件](#前提条件)
- [環境構築](#環境構築)
- [ビルド方法](#ビルド方法)
- [開発フロー](#開発フロー)
- [プロジェクト構造](#プロジェクト構造)
- [VS Code での開発](#vs-code-での開発)
- [よく使うコマンド](#よく使うコマンド)
- [学習リソース](#学習リソース)

---

## 概要

Möbius Gyrovector Space は双曲幾何学における座標系であり，Einstein の相対論的速度合成則や Möbius 変換と深く関連している．このプロジェクトでは，Lean4 を用いてその数学的構造を形式化し，幾何的な定理を証明することを目指す．

### 主な目標

- 開単位球上の Möbius 加法の定義
- Gyration（自己同型写像）の定義
- Gyro-結合則・Gyro-可換則の証明
- 双曲三角形の性質の形式化

---

## 前提条件

以下がインストールされている必要があります：

| ツール | 説明 | インストール方法 |
|--------|------|------------------|
| **elan** | Lean バージョンマネージャー | 下記参照 |
| **VS Code** | 推奨エディタ | https://code.visualstudio.com/ |
| **lean4 拡張機能** | VS Code 用 Lean4 サポート | VS Code 拡張機能から検索 |

### elan のインストール

```bash
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
```

インストール後，シェルを再起動するか以下を実行：

```bash
source ~/.elan/env
```

確認：

```bash
elan --version
lake --version
```

---

## 環境構築

### 1. リポジトリのクローン

```bash
git clone https://github.com/YOUR_USERNAME/MobiusGyrovector.git
cd MobiusGyrovector
```

### 2. Mathlib のキャッシュをダウンロード

Mathlib4 は非常に大きいため，ビルド済みキャッシュをダウンロードすることで時間を大幅に節約できます：

```bash
lake exe cache get
```

> ⚠️ **重要**: このコマンドは必ず実行してください．実行しないとビルドに数時間かかる可能性があります．

### 3. プロジェクトをビルド

```bash
lake build
```

---

## ビルド方法

### 基本的なビルド

```bash
lake build
```

### クリーンビルド（キャッシュを削除して再ビルド）

```bash
lake clean
lake build
```

### 特定のファイルのみチェック

```bash
lake build MobiusGyrovector.Basic
```

---

## 開発フロー

### 1. VS Code でプロジェクトを開く

```bash
code .
```

### 2. Lean ファイルを編集

`MobiusGyrovector/Basic.lean` などを開くと，自動的に型チェックが行われます．

### 3. Infoview を確認

VS Code の右側パネル（Lean Infoview）で：
- 現在の証明状態（ゴール）が表示される
- エラーメッセージが表示される
- `sorry` の箇所で残りのゴールが確認できる

### 4. 証明を書く

```lean
theorem example_thm : 1 + 1 = 2 := by
  -- ここに tactic を書く
  rfl
```

### 5. ビルドして確認

```bash
lake build
```

---

## プロジェクト構造

```
MobiusGyrovector/
├── lakefile.toml              # Lake 設定ファイル（依存関係等）
├── lean-toolchain             # 使用する Lean のバージョン
├── lake-manifest.json         # 依存パッケージのロック情報
├── MobiusGyrovector.lean      # メインモジュール（import 集約）
├── MobiusGyrovector/
│   └── Basic.lean             # 基本定義（Möbius 加法等）
└── .lake/                     # ビルド成果物（git 管理外）
```

### 各ファイルの役割

| ファイル | 説明 |
|----------|------|
| `lakefile.toml` | プロジェクト名，依存関係，ビルド設定を定義 |
| `lean-toolchain` | 使用する Lean バージョン（例: `leanprover/lean4:v4.26.0-rc2`） |
| `MobiusGyrovector.lean` | ライブラリのルートモジュール |
| `MobiusGyrovector/Basic.lean` | Möbius Gyrovector Space の基本定義 |

---

## VS Code での開発

### 推奨設定

1. **lean4 拡張機能をインストール**
   - VS Code の拡張機能パネルで「lean4」を検索

2. **プロジェクトを開く**
   - ファイル → フォルダを開く → `MobiusGyrovector` を選択

3. **Infoview パネルを表示**
   - 右上の「Infoview」ボタンをクリック
   - または `Ctrl+Shift+Enter` (Mac: `Cmd+Shift+Enter`)

### よく使うショートカット

| ショートカット | 機能 |
|----------------|------|
| `Ctrl+Shift+Enter` | Infoview を開く/閉じる |
| `Ctrl+.` | Quick Fix（エラー修正候補） |
| `F12` | 定義へジャンプ |
| `Shift+F12` | 参照を検索 |
| `Ctrl+Space` | 補完候補を表示 |

### Infoview の見方

カーソルを `sorry` の位置に置くと，現在の証明状態が表示されます：

```
⊢ a + 0 = a    ← これが証明すべきゴール
```

仮定がある場合：

```
a : ℕ           ← 仮定
h : a > 0       ← 仮定
⊢ a + 0 = a    ← ゴール
```

---

## よく使うコマンド

```bash
# 環境構築
lake exe cache get       # Mathlib キャッシュをダウンロード
lake update              # 依存関係を更新

# ビルド
lake build               # プロジェクト全体をビルド
lake build ModuleName    # 特定モジュールのみビルド
lake clean               # ビルド成果物を削除

# 開発
lake env lean file.lean  # 単一ファイルを直接チェック

# 情報
lake --help              # Lake のヘルプ
elan show                # 現在の Lean バージョンを表示
```

---

## 学習リソース

### 入門

| リソース | 説明 |
|----------|------|
| [Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/) | 公式チュートリアル |
| [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) | 数学証明の実践 |
| [ゼロから始めるLean言語入門](https://www.lambdanote.com/products/leanbook) | 日本語入門書（ラムダノート刊） |

### リファレンス

| リソース | 説明 |
|----------|------|
| [Mathlib4 Documentation](https://leanprover-community.github.io/mathlib4_docs/) | Mathlib の API ドキュメント |
| [Lean 4 Manual](https://lean-lang.org/lean4/doc/) | Lean 4 公式マニュアル |
| [Zulip Chat](https://leanprover.zulipchat.com/) | Lean コミュニティのチャット |

### Gyrovector Space 関連

- Ungar, A.A. "Analytic Hyperbolic Geometry and Albert Einstein's Special Theory of Relativity"
- Ungar, A.A. "Hyperbolic Triangle Centers"

---

## 基本的な証明の書き方

### Term-style（項による証明）

```lean
theorem add_comm (a b : ℕ) : a + b = b + a :=
  Nat.add_comm a b
```

### Tactic-style（タクティクによる証明）

```lean
theorem add_comm' (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b
```

### よく使う tactic

| Tactic | 説明 |
|--------|------|
| `rfl` | 定義的に等しいものを証明 |
| `exact h` | 仮定 `h` がそのままゴールと一致 |
| `apply h` | 仮定 `h` を適用 |
| `intro x` | 全称量化子や含意の仮定を導入 |
| `simp` | 簡約ルールで単純化 |
| `ring` | 環の等式を自動証明 |
| `norm_num` | 数値計算 |
| `sorry` | 証明を後回しにする（警告が出る） |

---

## トラブルシューティング

### `lake exe cache get` が失敗する

```bash
lake update
lake exe cache get
```

### ビルドが非常に遅い

Mathlib のキャッシュがダウンロードされていない可能性があります：

```bash
lake exe cache get
```

### VS Code で Lean が認識されない

1. elan が正しくインストールされているか確認：
   ```bash
   elan --version
   ```

2. VS Code を再起動

3. `lean-toolchain` ファイルが存在するか確認

---

## ライセンス

MIT License
