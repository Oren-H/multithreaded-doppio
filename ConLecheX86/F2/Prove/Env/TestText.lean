import ConLecheX86.F2.Prove.Env.EnvFind
import ConLecheX86.F2.Prove.Env.LitGroupTest
import ConLecheX86.F2.Prove.Env.FieldTest
import ConLecheX86.F2.Prove.Env.TowerTest
import ConLecheX86.F2.Prove.Lvl.ZeronessMeets
import ConLecheX86Text.Version14

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech
open X86WP (XHost XInfixAt)
open ConLecheX86.Model (Store)

namespace ConLecheX86.F2.Prove.Env.Tests

open ConLecheX86.Text.Version14

/-- A part of a file's program sits at the file's place plus its offset. -/
theorem placed_mid [XHost] {p a b c : Program} {k : Nat} (h : p = a ++ (b ++ c)) (hk : XInfixAt p k) :
    XInfixAt b (k + a.length) := by
  subst h
  exact XInfixAt.append_left (XInfixAt.append_right hk)

theorem nat_shape_text : ConLecheX86.F2.Prove.F9.PinsC.NatShape.code = fn.nat_shape := by rfl

theorem env_find_proj_text : ConLecheX86.F2.Prove.Env.FindProj.code = fn.env_find_proj := by rfl

theorem nat_lit_ok_text : fn.byte_env = fn.byte_env.take 0 ++ (codeNatLit ++ fn.byte_env.drop 24) := by rfl

theorem lit_table_ok_text : fn.byte_env = fn.byte_env.take 77 ++ (codeTbl ++ fn.byte_env.drop 100) := by rfl

theorem str_table_ok_text : fn.byte_env = fn.byte_env.take 100 ++ (codeStrTbl ++ fn.byte_env.drop 106) := by rfl

theorem byte_table_ok_text : fn.byte_env = fn.byte_env.take 106 ++ (codeByteTbl ++ fn.byte_env.drop 112) := by rfl

theorem type_valued_text : fn.byte_env = fn.byte_env.take 112 ++ (codeTV ++ fn.byte_env.drop 135) := by rfl

set_option maxRecDepth 8192 in
theorem field0_ok_text : fn.byte_env = fn.byte_env.take 135 ++ (codeF0 ++ fn.byte_env.drop 174) := by rfl

set_option maxRecDepth 8192 in
theorem byte_tower_ok_text : fn.byte_env = fn.byte_env.take 174 ++ (codeTower ++ fn.byte_env.drop 198) := by rfl

theorem env_find_text : ConLecheX86.F2.Prove.Env.EnvFind.code = fn.env_find := by rfl

theorem ib_strip_pis_text : ConLecheX86.F2.Prove.F11.G0.StripCode.code = fn.ib_strip_pis := by rfl

theorem of_list_on_text : fn.str_of_list = fn.str_of_list.take 29 ++ (codeOfList ++ fn.str_of_list.drop 56) := by rfl

variable [XHost] {k ks kp ko ke ki kz : Nat}

/-- **`env_find`, the pinned text.** -/
theorem env_find_meets (hk : XInfixAt fn.env_find k) :
    ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find") :=
  ConLecheX86.F2.Prove.Env.EnvFind.envFind_meets_code (env_find_text ▸ hk)

/-- **`type_valued`, the pinned text.** -/
theorem type_valued_meets (hk : XInfixAt fn.byte_env k) (he : XInfixAt fn.env_find ke)
    (hi : XInfixAt fn.ib_strip_pis ki) (hz : XInfixAt fn.lvl_zeroness kz) :
    typeValuedC.Meets 0 (Kraken.Labels.label! "type_valued") :=
  type_valued_test (placed_mid type_valued_text hk) (env_find_meets he)
    (letI := storeCtx
     ConLecheX86.F2.Prove.F11.G0.PiResult.ib_pi_result_meets_code (σ := Store) (ib_strip_pis_text ▸ hi))
    (ConLecheX86.F2.Prove.Lvl.Zeroness.lvl_zeroness_meets hz)

/-- **`nat_shape`, the pinned text.** -/
theorem nat_shape_meets (hk : XInfixAt fn.nat_shape k)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    shapeC.Meets 0 (Kraken.Labels.label! "nat_shape") :=
  nat_shape_test (nat_shape_text ▸ hk) hef

/-- **`env_find_proj`, the pinned text**, with the registers it keeps. -/
theorem env_find_proj_meetsK (hk : XInfixAt fn.env_find_proj k) :
    FindProj.envFindProjKC.Meets 0 (Kraken.Labels.label! "env_find_proj") :=
  FindProj.findProjK_meets_code (env_find_proj_text ▸ hk)

/-- **`lit_table_ok`, the pinned text.** -/
theorem lit_table_ok_meets (hk : XInfixAt fn.byte_env k) (hp : XInfixAt fn.env_find_proj kp) :
    tableC.Meets 0 (Kraken.Labels.label! "lit_table_ok") :=
  lit_table_ok_test (placed_mid lit_table_ok_text hk) (env_find_proj_meetsK hp)

/-- **`str_table_ok`, the pinned text.** -/
theorem str_table_ok_meets (hk : XInfixAt fn.byte_env k) (hp : XInfixAt fn.env_find_proj kp) :
    strTableC.Meets 0 (Kraken.Labels.label! "str_table_ok") :=
  str_table_ok_test (placed_mid str_table_ok_text hk) (lit_table_ok_meets hk hp)

/-- **`byte_table_ok`, the pinned text.** -/
theorem byte_table_ok_meets (hk : XInfixAt fn.byte_env k) (hp : XInfixAt fn.env_find_proj kp) :
    byteTableC.Meets 0 (Kraken.Labels.label! "byte_table_ok") :=
  byte_table_ok_test (placed_mid byte_table_ok_text hk) (lit_table_ok_meets hk hp)

/-- **`field0_ok`, the pinned text.** -/
theorem field0_ok_meets (hk : XInfixAt fn.byte_env k) (hp : XInfixAt fn.env_find_proj kp)
    (he : XInfixAt fn.env_find ke) (hi : XInfixAt fn.ib_strip_pis ki) (hz : XInfixAt fn.lvl_zeroness kz) :
    fieldC.Meets 0 (Kraken.Labels.label! "field0_ok") :=
  field0_ok_test (placed_mid field0_ok_text hk) (env_find_proj_meetsK hp) (type_valued_meets hk he hi hz)

/-- **`byte_tower_ok`, the pinned text.** -/
theorem byte_tower_ok_meets (hk : XInfixAt fn.byte_env k) (hp : XInfixAt fn.env_find_proj kp)
    (he : XInfixAt fn.env_find ke) (hi : XInfixAt fn.ib_strip_pis ki) (hz : XInfixAt fn.lvl_zeroness kz) :
    byteTowerEC.Meets 0 (Kraken.Labels.label! "byte_tower_ok") :=
  byte_tower_ok_test (placed_mid byte_tower_ok_text hk) (field0_ok_meets hk hp he hi hz)

/-- **`nat_lit_ok`, the pinned text.** -/
theorem nat_lit_ok_meets (hk : XInfixAt fn.byte_env k) (hs : XInfixAt fn.nat_shape ks)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    natLitEC.Meets 0 (Kraken.Labels.label! "nat_lit_ok") :=
  nat_lit_ok_test (placed_mid nat_lit_ok_text hk) (nat_shape_meets hs hef)

/-- **`of_list_on`, the pinned text.** -/
theorem of_list_on_meets (ho : XInfixAt fn.str_of_list ko) (hk : XInfixAt fn.byte_env k)
    (hp : XInfixAt fn.env_find_proj kp) (hs : XInfixAt fn.nat_shape ks)
    (hef : ConLecheX86.F2.Prove.Env.envFindC.Meets 0 (Kraken.Labels.label! "env_find")) :
    ofListC.Meets 0 (Kraken.Labels.label! "of_list_on") :=
  of_list_on_test (placed_mid of_list_on_text ho) (str_table_ok_meets hk hp) (nat_shape_meets hs hef)

end ConLecheX86.F2.Prove.Env.Tests
