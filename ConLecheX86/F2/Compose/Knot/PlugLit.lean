import ConLecheX86Text.Version29
import ConLecheX86.F2.Compose.Knot.PlugLitAt
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part2
import ConLecheX86.F2.Compose.Placed3.Part3
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Compose.Placed3.New
import ConLecheX86.Carry.Tie
import ConLecheX86.F2.Prove.Env.EnvFindX
import ConLecheX86.F2.Prove.Store.GenMkFull2
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Text
import ConLecheX86.F2.Prove.Env.EnvFindXText

open Kraken.X64

open X86WP (XHost XInfixAt)
open ConLecheX86.Compose (HostOf)

namespace ConLecheX86.F2.Compose.Knot.PlugLit

variable [XHost] [HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata]

/-- **The places of the files and the contracts of the makers**, in the host of the whole text. -/
theorem parts : Parts := by
  obtain ⟨_, p_ef⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_env_find
  obtain ⟨_, p_gf⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix
  obtain ⟨_, p_nl⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_st_mk_natlit
  obtain ⟨_, p_app⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_app
  obtain ⟨_, p_fp⟩ := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata)
    ConLecheX86.F2.Compose.Placed3.inf3_env_find_proj
  exact
    { byteLit := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_byte_lit
      byteEnv := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_byte_env
      reduceByte := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_reduce_byte
      mkByteLit := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_st_mk_bytelit
      litOk := HostOf.placed (ro := ConLecheX86.Text.Version29.rodata) ConLecheX86.F2.Compose.Placed3.inf3_lit_ok
      findProj := ⟨_, (ConLecheX86.Carry.Tie.env_find_proj).symm ▸ p_fp⟩
      find := ConLecheX86.F2.Prove.Env.EnvFindX.env_find_meetsX p_ef
      genFix := ConLecheX86.F2.Prove.Store.GenFix.st_gen_fix_meets_f2 p_gf
      natLit := ConLecheX86.F2.Prove.Store.GenMk.st_mk_natlit_meets_d10 p_nl p_gf
      app := ConLecheX86.F2.Prove.Store.MkApp.st_mk_app_meets_f2 p_app }

/-- **`lit_type` at every map and views.** -/
theorem litTypeAt (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) : LitTypeAt M V := litTypeAt_of parts M V

/-- **`lit_proj` at every map and views.** -/
theorem litProjAt (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) : LitProjAt M V := litProjAt_of parts M V

/-- **`reduce_byte` at every map, views and rank under the knot.** -/
theorem reduceByteAt (M : ConLecheX86.F2.Prove.F0.LayoutMap.LMap) {Lb : Nat} (_hM : M.Is Lb)
    (V : ConLecheX86.F2.Compose.Views) : ReduceByteAt M V := reduceByteAt_of parts M V

end ConLecheX86.F2.Compose.Knot.PlugLit
