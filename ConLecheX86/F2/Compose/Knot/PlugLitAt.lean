import ConLecheX86Text.Version26
import ConLecheX86.F2.Compose.Knot.PlugLitDefs
import ConLecheX86.F2.Compose.Bridge.TestsKnotM
import ConLecheX86.F2.Compose.Bridge.LitStoredKM
import ConLecheX86.F2.Compose.Bridge.MkByteLitKM
import ConLecheX86.F2.Compose.Bridge.LitViewM
import ConLecheX86.F2.Compose.Bridge.MkNatLitKM
import ConLecheX86.F2.Compose.Bridge.MakerAppM
import ConLecheX86.F2.Prove.Env.TestText
import ConLecheX86.F2.Compose.F7Edges.F7Edges07Lit
import ConLecheX86.F2.Prove.F1.ReaderTexts
import ConLecheX86.F2.Prove.F7.SlcLink
import ConLecheX86.F2.Prove.F7.ByteLit.LitType
import ConLecheX86.F2.Prove.F7.ByteLit.LitProj.Meets
import ConLecheX86.F2.Prove.F7.ByteLit.ByteData.Meets
import ConLecheX86.F2.Prove.F7.ByteLit.ReduceByte.Placed
import ConLecheX86.F2.Prove.Env.TestTextText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Model
open ConLecheX86.F2.Prove.F0.LayoutMap (LMap)

namespace ConLecheX86.F2.Compose.Knot.PlugLit

/-! ## The files of the text -/

/-- `byte_lit.s` is `lit_stored`, `lit_type`, `lit_proj` and `byte_lit_data`. -/
theorem byte_lit_text :
    ConLecheX86.F2.Prove.F7.LitC.Stored.code ++ (ConLecheX86.F2.Prove.F7.LitType.code ++
      (ConLecheX86.F2.Prove.F7.LitProj.code ++ ConLecheX86.F2.Prove.F7.ByteData.code)) =
      ConLecheX86.Text.Version26.fn.byte_lit := by rfl

/-- `lit_ok.s` is `lit_ok`. -/
theorem lit_ok_text : ConLecheX86.F2.Prove.F7.LitOk.code = ConLecheX86.Text.Version26.fn.lit_ok := by rfl

/-! ## What is taken -/

/-- The places of the files and the contracts of the makers and of `env_find`. -/
structure Parts [XHost] : Prop where
  byteLit : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.byte_lit k
  byteEnv : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.byte_env k
  reduceByte : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.reduce_byte k
  mkByteLit : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.st_mk_bytelit k
  litOk : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.lit_ok k
  findProj : ∃ k, XInfixAt ConLecheX86.Text.Version26.fn.env_find_proj k
  find : ConLecheX86.F2.Prove.Env.envFindX.Meets 0 (Kraken.Labels.label! "env_find")
  genFix : ConLecheX86.F2.Prove.Store.GenFix.genFixC.Meets 0 (Kraken.Labels.label! "st_gen_fix")
  natLit : ConLecheX86.F2.Prove.Store.MkNatLit.mkNatLitC.Meets 0 (Kraken.Labels.label! "st_mk_natlit")
  app : ConLecheX86.F2.Prove.Store.MkApp.mkAppC2.Meets 0 (Kraken.Labels.label! "st_mk_app")

/-! ## The callees at the map's view -/

section Lifts

variable [XHost] (hP : Parts) (M : LMap) (V : ConLecheX86.F2.Compose.Views)
include hP

/-- The view of the lifts. -/
local notation "W" => ConLecheX86.F2.Prove.View.WholeM.wholeKView M (ConLecheX86.F2.Compose.Views.WL V)

/-- **`lit_ok`**, every mask. -/
theorem litOk_at {nd : Nat} (h : 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.litOkK W nd).Meets 0 (Kraken.Labels.label! "lit_ok") := by
  obtain ⟨_, p⟩ := hP.litOk
  exact ConLecheX86.F2.Compose.Bridge.LitKnotM.litOkK_of_litOkCM M V.WL
    (fun {_} {_} {_} hwf hd => ConLecheX86.F2.Prove.F7.Slc.nameH_hit' hwf hd)
    (ConLecheX86.F2.Compose.Bridge.LitKnotM.litBasisWk_of_keptOKWM M)
    (ConLecheX86.F2.Prove.F7.LitOk.litOkC_of_X fun μ =>
      ConLecheX86.F2.Prove.F7.LitOk.litOk_meets_code (lit_ok_text ▸ p) μ hP.find) h

/-- **`lit_ok`** at the mask of the byte array literals. -/
theorem litByte_at {nd : Nat} (h : 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.litByteK W nd).Meets 0 (Kraken.Labels.label! "lit_ok") :=
  ConLecheX86.F2.Compose.F7Edges07.litByteK_of_litOkK (litOk_at hP M V h)

/-- **`lit_stored`**. -/
theorem litStored_at {nd : Nat} (h : 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.litStoredK W nd).Meets 0 (Kraken.Labels.label! "lit_stored") := by
  obtain ⟨_, p⟩ := hP.byteLit
  obtain ⟨_, q⟩ := hP.litOk
  rw [← byte_lit_text] at p
  exact ConLecheX86.F2.Compose.Bridge.LitStoredKM.litStoredK_of_litStoredCM M V.WL
    (ConLecheX86.F2.Compose.Bridge.LitStoredKM.litStoredC_of_X fun h w =>
      ConLecheX86.F2.Prove.F7.LitC.Stored.lit_stored_meets_code p.append_left
        (ConLecheX86.F2.Prove.F7.LitOk.litOk_meets_code (lit_ok_text ▸ q) 2 hP.find)
        (ConLecheX86.F2.Prove.F7.LitOk.litOk_meets_code (lit_ok_text ▸ q) 4 hP.find) h w) h

/-- **`str_table_ok`**. -/
theorem strTable_at {nd : Nat} (h : 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.strTableK W nd).Meets 0 (Kraken.Labels.label! "str_table_ok") := by
  obtain ⟨_, p⟩ := hP.byteEnv
  obtain ⟨_, q⟩ := hP.findProj
  exact ConLecheX86.F2.Compose.Bridge.TestsKnotM.strTableK_of_eC M V.WL h
    (ConLecheX86.F2.Prove.Env.Tests.str_table_ok_meets p q)

/-- **`byte_table_ok`**. -/
theorem byteTable_at {nd : Nat} (h : 16 ≤ nd) :
    (ConLecheX86.F2.Prove.F7.byteTableK W nd).Meets 0 (Kraken.Labels.label! "byte_table_ok") := by
  obtain ⟨_, p⟩ := hP.byteEnv
  obtain ⟨_, q⟩ := hP.findProj
  exact ConLecheX86.F2.Compose.Bridge.TestsKnotM.byteTableK_of_eC M V.WL h
    (ConLecheX86.F2.Prove.Env.Tests.byte_table_ok_meets p q)

/-- **`st_mk_bytelit`**. -/
theorem mkByteLit_at (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkByteLitK W nd).Meets 0 (Kraken.Labels.label! "st_mk_bytelit") := by
  obtain ⟨_, p⟩ := hP.mkByteLit
  exact ConLecheX86.F2.Compose.Bridge.MkByteLitKM.mkByteLitK_of_mkByteLitCM M V.WL _ rfl
    (ConLecheX86.F2.Compose.Bridge.LitKnotM.litResOK_of_kRepM M V.WL)
    (ConLecheX86.F2.Prove.F1.ReaderTexts.st_mk_bytelit_meets p hP.genFix) nd

/-- **`st_mk_natlit`**. -/
theorem mkNatLit_at (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkNatLitK W nd).Meets 0 (Kraken.Labels.label! "st_mk_natlit") :=
  ConLecheX86.F2.Compose.Bridge.MkNatLitKM.mkNatLitK_of_mkNatLitCM M V.WL _ rfl
    (ConLecheX86.F2.Compose.Bridge.LitKnotM.litResOK_of_kRepM M V.WL) hP.natLit nd

/-- **`st_mk_app`**. -/
theorem mkApp_at (nd : Nat) :
    (ConLecheX86.F2.Prove.F7.mkAppK W nd).Meets 0 (Kraken.Labels.label! "st_mk_app") :=
  ConLecheX86.F2.Compose.Bridge.MakerAppM.mkAppK_of_mkAppCM M V.WL hP.app nd

/-- **`byte_lit_data`**, with 65568 bytes of stack. -/
theorem byteData_at :
    (ConLecheX86.F2.Prove.F7.byteDataK W 65568).Meets 0 (Kraken.Labels.label! "byte_lit_data") := by
  obtain ⟨_, p⟩ := hP.byteLit
  rw [← byte_lit_text] at p
  exact ConLecheX86.F2.Prove.F7.ByteData.byte_lit_data_meets_code W p.append_right.append_right.append_right
    (nc := 65536) (by omega) (mkNatLit_at hP M V 65536) (mkApp_at hP M V 65536)
    (ConLecheX86.F2.Compose.Bridge.LitViewM.litView_wholeM M V.WL)

/-! ## The routines -/

/-- **`lit_type` as the knot's plug of `infer_body` takes it.** -/
theorem litTypeAt_of : LitTypeAt M V := by
  obtain ⟨_, p⟩ := hP.byteLit
  rw [← byte_lit_text] at p
  exact ⟨65552, by unfold ConLecheX86.Prove.F7.cStackSlack; omega,
    ConLecheX86.F2.Prove.F7.LitType.lit_type_meets_code
      (ConLecheX86.F2.Prove.F7.KView.withEnv W) p.append_right.append_left (nc := 65536) (by omega)
      (litStored_at hP M V (by omega)) (strTable_at hP M V (by omega)) (byteTable_at hP M V (by omega))
      (ConLecheX86.F2.Compose.Bridge.LitViewM.litView_withEnv_wholeM M V.WL)⟩

/-- **`lit_proj` as the knot's plug of `reduce_proj` takes it.** -/
theorem litProjAt_of : LitProjAt M V := by
  obtain ⟨_, p⟩ := hP.byteLit
  rw [← byte_lit_text] at p
  exact ⟨65568, by unfold ConLecheX86.Prove.F7.cStackSlack; omega,
    ConLecheX86.F2.Prove.F7.LitProj.lit_proj_meets_code
      (ConLecheX86.F2.Prove.F7.KView.withEnv W) p.append_right.append_right.append_left (nc := 65536) (by omega)
      (litStored_at hP M V (by omega)) (strTable_at hP M V (by omega)) (byteTable_at hP M V (by omega))
      (mkByteLit_at hP M V 65536) (Nat.le_refl _) (byteData_at hP M V)
      (ConLecheX86.F2.Compose.Bridge.LitViewM.litView_withEnv_wholeM M V.WL)⟩

/-- **`reduce_byte` as the knot's plug of `reduce_nat` takes it.** -/
theorem reduceByteAt_of : ReduceByteAt M V := by
  obtain ⟨_, p⟩ := hP.reduceByte
  intro f hKB
  exact ConLecheX86.F2.Prove.F7.ReduceByte.reduce_byte_meets W (ConLecheX86.F2.Prove.F7.KnotWc.Km V.L2) p
    (nc := 65536) (Nat.le_refl _) (litByte_at hP M V (by omega)) (mkNatLit_at hP M V 65536)
    (ConLecheX86.F2.Compose.Bridge.LitViewM.litView_wholeM M V.WL) f hKB

end Lifts

end ConLecheX86.F2.Compose.Knot.PlugLit
