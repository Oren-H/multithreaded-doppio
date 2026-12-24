import ConLecheX86Text.Version29
import ConLecheX86.Compose.HostOf
import ConLecheX86Text.F2
import ConLecheX86.F2.Compose.Placed3.Part1
import ConLecheX86.F2.Compose.Placed3.Part4
import ConLecheX86.F2.Prove.F5.SpineText2
import ConLecheX86.F2.Prove.F5.HasLooseBVarStated2
import ConLecheX86.F2.Prove.F5.Wscoped2C
import ConLecheX86.F2.Prove.Store.GenMk2
import ConLecheX86.F2.Prove.Store.GenFixProof2
import ConLecheX86.F2.Prove.Store.MkProj2
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Compose.FieldsF7
import ConLecheX86.F2.Prove.Store.GenFix0Proof2
import ConLecheX86.F2.Prove.Store.MkProj2Text
import ConLecheX86.F2.Prove.Store.GenFix0Proof2Text

open Kraken.X64

open X86WP
open X86WP (XHost XInfixAt)

namespace ConLecheX86.F2.Compose.Values.PartF7

variable [XHost]

theorem spine_len_of_placed {code : Program} (ro : Program) [ConLecheX86.Compose.HostOf code ro]
    (P_spine : ConLecheX86.Text.F2.fn.spine <:+: code) :
    ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_spine
  exact ConLecheX86.F2.Prove.F5.Spine.spine_len_meets_f2 h

theorem spine_fill_of_placed {code : Program} (ro : Program) [ConLecheX86.Compose.HostOf code ro]
    (P_spine : ConLecheX86.Text.F2.fn.spine <:+: code) :
    ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_spine
  exact ConLecheX86.F2.Prove.F5.Spine.spine_fill_meets_f2 h

theorem has_loose_bvar_in_of_placed {code : Program} (ro : Program) [ConLecheX86.Compose.HostOf code ro]
    (P_has_loose_bvar : ConLecheX86.Text.F2.fn.has_loose_bvar <:+: code) :
    ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_has_loose_bvar
  exact ConLecheX86.F2.Prove.F5.HLB.has_loose_bvar_in_meets_f2 h

theorem walk_wrap_of_placed {code : Program} (ro : Program) [ConLecheX86.Compose.HostOf code ro]
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code) :
    ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_walk_wrap
  exact ConLecheX86.F2.Prove.Walk.Wrap.walk_wrap_meets_f2 h

theorem wscoped_of_placed {code : Program} (ro : Program) [ConLecheX86.Compose.HostOf code ro]
    (h_wscoped2 : ∀ {k : Nat}, XInfixAt ConLecheX86.Text.Version29.fn.wscoped k →
      ConLecheX86.Prove.Walk.Wrap.wrapC.Meets 0 (Kraken.Labels.label! "walk_wrap") →
      ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2C.Meets 0 (Kraken.Labels.label! "wscoped"))
    (P_wscoped : ConLecheX86.Text.Version29.fn.wscoped <:+: code)
    (P_walk_wrap : ConLecheX86.Text.F2.fn.walk_wrap <:+: code) :
    ConLecheX86.F2.Prove.F5.Wscoped2.wscoped2C.Meets 0 (Kraken.Labels.label! "wscoped") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_wscoped
  exact h_wscoped2 h (walk_wrap_of_placed ro P_walk_wrap)

theorem mk_const_of_placed {code : Program} (ro : Program) [ConLecheX86.Compose.HostOf code ro]
    (P_st_mk_const : ConLecheX86.Text.Version29.fn.st_mk_const <:+: code)
    (P_st_gen_fix : ConLecheX86.Text.Version29.fn.st_gen_fix <:+: code) :
    ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_const
  obtain ⟨_, hg⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_gen_fix
  exact ConLecheX86.F2.Prove.Store.GenMk.st_mk_const_meets_f2 h
    (ConLecheX86.F2.Prove.Store.GenFix0.st_gen_fix0_meets_f2 hg)

theorem mk_proj_of_placed {code : Program} (ro : Program) [ConLecheX86.Compose.HostOf code ro]
    (P_st_mk_proj : ConLecheX86.Text.Version29.fn.st_mk_proj <:+: code) :
    ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj") := by
  obtain ⟨_, h⟩ := ConLecheX86.Compose.HostOf.placed (ro := ro) P_st_mk_proj
  exact ConLecheX86.F2.Prove.Store.MkProj.st_mk_proj_meets_f2 h

theorem fields_at_f2 [ConLecheX86.Compose.HostOf ConLecheX86.Text.Version29.code ConLecheX86.Text.Version29.rodata] :
    ConLecheX86.F2.Prove.F5.Spine.spineLenC2.Meets 0 (Kraken.Labels.label! "spine_len") ∧
    ConLecheX86.F2.Prove.F5.Spine.spineFillC2.Meets 0 (Kraken.Labels.label! "spine_fill") ∧
    ConLecheX86.F2.Prove.F5.Read.hasLooseBVarInC.Meets 0 (Kraken.Labels.label! "has_loose_bvar_in") ∧
    ConLecheX86.F2.Prove.Store.MkConst.mkConstC.Meets 0 (Kraken.Labels.label! "st_mk_const") ∧
    ConLecheX86.F2.Prove.Store.MkProj.mkProjC.Meets 0 (Kraken.Labels.label! "st_mk_proj") :=
  ⟨spine_len_of_placed ConLecheX86.Text.Version29.rodata ConLecheX86.F2.Compose.Placed3.inf3_spine,
   spine_fill_of_placed ConLecheX86.Text.Version29.rodata ConLecheX86.F2.Compose.Placed3.inf3_spine,
   has_loose_bvar_in_of_placed ConLecheX86.Text.Version29.rodata ConLecheX86.F2.Compose.Placed3.inf3_has_loose_bvar,
   mk_const_of_placed ConLecheX86.Text.Version29.rodata ConLecheX86.F2.Compose.Placed3.inf3_st_mk_const
     ConLecheX86.F2.Compose.Placed3.inf3_st_gen_fix,
   mk_proj_of_placed ConLecheX86.Text.Version29.rodata ConLecheX86.F2.Compose.Placed3.inf3_st_mk_proj⟩

end ConLecheX86.F2.Compose.Values.PartF7

namespace ConLecheX86.F2.Compose.Values.PartF7

variable [XHost]

end ConLecheX86.F2.Compose.Values.PartF7
