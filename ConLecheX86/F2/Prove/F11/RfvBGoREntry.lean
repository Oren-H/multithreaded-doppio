import ConLecheX86.F2.Prove.F11.RfvBGoCuts
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.HoleBStable
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvBC
import ConLecheX86.F2.Prove.F11.RfvBCode
import ConLecheX86.F2.Prove.F11.RfvPolicy
import ConLecheX86.F2.Prove.F11.Tier
import ConLecheX86.F2.Prove.F11.View
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.KCall
import ConLecheX86.F2.Prove.F7.KOut
import ConLecheX86.F2.Prove.F7.Knot
import ConLecheX86.F2.Prove.F9.PinsB.Iface
import ConLecheX86.F2.Prove.F9.PinsC.Iface
import ConLecheX86.F2.Store.Acc2
import ConLecheX86.F2.Prove.Store.BvarView
import ConLecheX86.F2.Prove.Store.GenMakers2
import ConLecheX86.F2.Prove.Store.GenMakersVC
import ConLecheX86.F2.Prove.Store.GenView
import ConLecheX86.F2.Prove.Store.MakerC
import ConLecheX86.F2.Prove.Store.MakersVC
import ConLecheX86.F2.Prove.Store.MkApp2
import ConLecheX86.F2.Prove.Store.MkApp2Code
import ConLecheX86.F2.Store.StoreLemmas2
import ConLecheX86.F2.Store.Tables2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Gen.OpenIf
import ConLecheX86.F2.Prove.F11.RfvGoCuts
import ConLecheX86.F2.Prove.F11.RfvGoREntry

open Kraken.X64

open Kraken.X64
open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
namespace ConLecheX86.F2.Prove.F11.RfvB.GoM

open ConLecheX86.F2.Prove.F11.Replace (rfv_leaf)
open ConLecheX86.F2.Prove.F11.Rfv.GoM (comp_of_tag hdr_tag8 leaf_of_tags lim_le tag_eq tag_ne v_fvar zext_rdi)

open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvBCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.RfvB
variable [XHost]

/-- The registers at a cut reached from the entry with nothing pushed. -/
theorem at0_of {V : Tables2} {dm dd : Nat} {x : RA V} {s s' : MachineData} (hE : EF V dm dd x s)
    (hsp : s'.regs.rsp = s.regs.rsp) (hdi : s'.regs.rdi = s.regs.rdi) (hsv : Kraken.X64.SysV.SavedRegs s s')
    (hdf : s'.df = s.df) (hk : Kept s s') (hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat) : At0 dm dd x s s' :=
  ⟨hsp, hdi, hsv, hdf.trans hE.df, hk, hE, hge⟩

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvBCode.code k) (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (ConLecheX86.F2.Prove.F11.RfvB.GoM.cuts V dm dd x R ra t).Region ((goC V dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hE⟩ := hpre
  subst hst
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := hE.stk.ret hE.dd64
  have h56 := hE.r56
  have hdec := hE.hdec
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have htag : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = BitVec.ofNat 8 (tagOf (.e v)) :=
    hdr_tag8 hE.iok hv
  have hix : s.regs.rdi.toBitVec.toNat < x.img.us.length := by have := (MkApp.kid_facts2 hE.iok hdec).2.1; simp only [ConLecheX86.F2.Prove.F11.Rfv.GoM.hOf] at this; lia
  obtain ⟨hwS, hwB, -, -, -⟩ := id hE.sacc
  rw [goC_pre]
  simp only [GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.ofA]
  as_aux_lemma =>
    xrun hk
    ·
      xend
      exact go_end ⟨GiveUp.exhausted, rfl, rfl, hE.df, ⟨rfl, rfl, rfl, rfl⟩⟩ hm (by xaf)
    ·
      rename_i hg h2
      rw [htag] at h2
      obtain ⟨i, ty, rfl⟩ := v_fvar (tag_eq (by decide) h2)
      xcut (.fvar i ty)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), hv⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.ofA]
        xsep hm
    · rename_i hg h2 h5
      rw [htag] at h5
      xcut (.memo v)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), rfl, hv,
          comp_of_tag (Or.inl (tag_eq (by decide) h5))⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.ofA]
        xsep hm
    · rename_i hg h2 h5 h6
      rw [htag] at h6
      xcut (.memo v)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), rfl, hv,
          comp_of_tag (Or.inr (Or.inl (tag_eq (by decide) h6)))⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.ofA]
        xsep hm
    · rename_i hg h2 h5 h6 h7
      rw [htag] at h7
      xcut (.memo v)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), rfl, hv,
          comp_of_tag (Or.inr (Or.inr (Or.inl (tag_eq (by decide) h7))))⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.ofA]
        xsep hm
    · rename_i hg h2 h5 h6 h7 h8
      rw [htag] at h8
      xcut (.memo v)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), rfl, hv,
          comp_of_tag (Or.inr (Or.inr (Or.inr (Or.inl (tag_eq (by decide) h8)))))⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.ofA]
        xsep hm
    · rename_i hg h2 h5 h6 h7 h8 h11
      rw [htag] at h11
      xcut (.memo v)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), rfl, hv,
          comp_of_tag (Or.inr (Or.inr (Or.inr (Or.inr (tag_eq (by decide) h11)))))⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.ofA]
        xsep hm
    ·
      rename_i hg h2 h5 h6 h7 h8 h11
      rw [htag] at h2 h5 h6 h7 h8 h11
      have hleaf := leaf_of_tags (tag_ne h2) (tag_ne h5) (tag_ne h6) (tag_ne h7) (tag_ne h8) (tag_ne h11)
      xend
      refine go_ret' (ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.ofA x) rfl hE.df ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
        (by have := hE.dd64; lia) ?_ hE.gs ?_
      · show ConLecheX86.F2.Prove.F11.Replace.rfv _ _ _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, x.st)
        rw [zext_rdi hE.h32]
        exact rfv_leaf hv hleaf
      · simp only [GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.RfvB.GoM.GS.ofA]
        exact hm

end ConLecheX86.F2.Prove.F11.RfvB.GoM
