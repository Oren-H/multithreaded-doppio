import ConLecheX86.F2.Prove.F11.RfvGoCuts
import ConLecheX86.F2.Prove.Walk.LiftModel
import ConLecheX86.F2.Prove.Env.Base
import ConLecheX86.F2.Prove.Env.Contracts
import ConLecheX86.F2.Prove.Env.Step
import ConLecheX86.F2.Prove.Env.View
import ConLecheX86.F2.Prove.F11.HoleMStable
import ConLecheX86.F2.Prove.F11.ReplacePure
import ConLecheX86.F2.Prove.F11.RfvC
import ConLecheX86.F2.Prove.F11.RfvCode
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
import ConLecheX86.F2.Prove.Walk.Wrap
import ConLecheX86.F2.Prove.F9.PinListPass2Spec
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Model.Ind ConLecheX86.Prove.Store
open_if_ns ConLecheX86.F2.Prove.Store
  ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.F11.Rfv.GoM
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F11 ConLecheX86.Prove.F11.Rfv ConLecheX86.Prove.F11.Rfv.GoM

open_if_ns ConLecheX86.Prove.F11.Replace
open ConLecheX86.F2.Prove.F11.RfvCode
open_if_ns ConLecheX86.F2.Prove.F11 ConLecheX86.F2.Prove.F11.Replace ConLecheX86.F2.Prove.F11.Rfv

theorem tag_lt (v : NodeE) : tagOf (.e v) < 256 := by
  cases v <;> simp [ConLecheX86.Prove.Store.tagOf]

/-- The low byte of the header word of a viewed node is its tag. -/
theorem hdr_tag8 {st : Store} {img : StoreImg2} (hok : StoreImgOK2 st img) {h : Handle} {v : NodeE}
    (hv : st.viewE? h = some v) : BitVec.setWidth 8 (img.us.getD h 0#32) = BitVec.ofNat 8 (tagOf (.e v)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tag_lt v)]
  exact viewE_tag hok.arena hv

theorem tag_eq {v : NodeE} {n : Nat} (hn : n < 256)
    (h : BitVec.ofNat 8 (tagOf (.e v)) = BitVec.ofNat 8 n) : tagOf (.e v) = n := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt (tag_lt v), Nat.mod_eq_of_lt hn] at this
  exact this

theorem tag_ne {v : NodeE} {n : Nat} (h : (BitVec.ofNat 8 (tagOf (.e v)) == BitVec.ofNat 8 n) = false) :
    tagOf (.e v) ≠ n := by
  intro he
  rw [he] at h
  simp at h

theorem v_fvar {v : NodeE} (h : tagOf (.e v) = 2) : ∃ i ty, v = .fvar i ty := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf]

theorem comp_of_tag {v : NodeE}
    (h : tagOf (.e v) = 5 ∨ tagOf (.e v) = 6 ∨ tagOf (.e v) = 7 ∨ tagOf (.e v) = 8 ∨ tagOf (.e v) = 11) :
    IsComp v := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsComp]

theorem leaf_of_tags {v : NodeE} (h2 : tagOf (.e v) ≠ 2) (h5 : tagOf (.e v) ≠ 5) (h6 : tagOf (.e v) ≠ 6)
    (h7 : tagOf (.e v) ≠ 7) (h8 : tagOf (.e v) ≠ 8) (h11 : tagOf (.e v) ≠ 11) : IsLeafR v := by
  cases v <;> simp_all [ConLecheX86.Prove.Store.tagOf, IsLeafR]

theorem lim_le {r l : BitVec 64} (h : r.ult l = false) : l.toNat ≤ r.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h; omega

theorem zext_rdi {r : BitVec 64} (h : r.toNat < 2 ^ 32) : (BitVec.setWidth 64 (BitVec.setWidth 32 r)).toNat = r.toNat := by
  simp only [BitVec.toNat_setWidth]; omega

variable [XHost]

/-- The registers at a cut reached from the entry with nothing pushed. -/
theorem at0_of {V : Tables2} {dm dd : Nat} {x : RA V} {s s' : MachineData} (hE : EF V dm dd x s)
    (hsp : s'.regs.rsp = s.regs.rsp) (hdi : s'.regs.rdi = s.regs.rdi) (hsv : Kraken.X64.SysV.SavedRegs s s')
    (hdf : s'.df = s.df) (hk : Kept s s') (hge : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat) : At0 dm dd x s s' :=
  ⟨hsp, hdi, hsv, hdf.trans hE.df, hk, hE, hge⟩

set_option maxHeartbeats 4000000 in
theorem r_entry {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F11.RfvCode.code k) (V : Tables2) (dm dd : Nat) (x : RA V) (R : SepProp)
    (ra : Int64) (t : MachineData) :
    (ConLecheX86.F2.Prove.F11.Rfv.GoM.cuts V dm dd x R ra t).Region ((goC V dm dd).Outcome dd x R ra t) .entry := by
  xenter hk
  obtain ⟨hst, hE⟩ := hpre
  subst hst
  have hrs0 : RdOK s.regs.rsp.toBitVec 8 := hE.stk.ret hE.dd64
  have h56 := hE.r56
  have hdec := hE.hdec
  obtain ⟨v, hv⟩ := view_of_isSome hdec
  have htag : BitVec.setWidth 8 (x.img.us.getD s.regs.rdi.toBitVec.toNat 0#32) = BitVec.ofNat 8 (tagOf (.e v)) :=
    hdr_tag8 hE.iok hv
  have hix : s.regs.rdi.toBitVec.toNat < x.img.us.length := by have := (MkApp.kid_facts2 hE.iok hdec).2.1; simp only [hOf] at this; omega
  obtain ⟨hwS, hwB, -, -, -⟩ := id hE.sacc
  rw [goC_pre]
  simp only [GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA]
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
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA]
        xsep hm
    · rename_i hg h2 h5
      rw [htag] at h5
      xcut (.memo v)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), rfl, hv,
          comp_of_tag (Or.inl (tag_eq (by decide) h5))⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA]
        xsep hm
    · rename_i hg h2 h5 h6
      rw [htag] at h6
      xcut (.memo v)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), rfl, hv,
          comp_of_tag (Or.inr (Or.inl (tag_eq (by decide) h6)))⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA]
        xsep hm
    · rename_i hg h2 h5 h6 h7
      rw [htag] at h7
      xcut (.memo v)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), rfl, hv,
          comp_of_tag (Or.inr (Or.inr (Or.inl (tag_eq (by decide) h7))))⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA]
        xsep hm
    · rename_i hg h2 h5 h6 h7 h8
      rw [htag] at h8
      xcut (.memo v)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), rfl, hv,
          comp_of_tag (Or.inr (Or.inr (Or.inr (Or.inl (tag_eq (by decide) h8)))))⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA]
        xsep hm
    · rename_i hg h2 h5 h6 h7 h8 h11
      rw [htag] at h11
      xcut (.memo v)
      · exact ⟨at0_of hE rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl, rfl⟩ (lim_le hg), rfl, hv,
          comp_of_tag (Or.inr (Or.inr (Or.inr (Or.inr (tag_eq (by decide) h11)))))⟩
      · simp only [Mem0, GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA]
        xsep hm
    ·
      rename_i hg h2 h5 h6 h7 h8 h11
      rw [htag] at h2 h5 h6 h7 h8 h11
      have hleaf := leaf_of_tags (tag_ne h2) (tag_ne h5) (tag_ne h6) (tag_ne h7) (tag_ne h8) (tag_ne h11)
      xend
      refine go_ret' (ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA x) rfl hE.df ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩
        (by have := hE.dd64; omega) ?_ hE.gs ?_
      · show ConLecheX86.F2.Prove.F11.Replace.rfv _ _ _ = some ((BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdi.toBitVec)).toNat, x.st)
        rw [zext_rdi hE.h32]
        exact rfv_leaf hv hleaf
      · simp only [GCells, RCells, StoreCells2, HotCells, WalkCells, ConLecheX86.F2.Prove.F11.Rfv.GoM.GS.ofA]
        exact hm

end ConLecheX86.F2.Prove.F11.Rfv.GoM
