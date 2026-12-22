import ConLecheX86.F2.Prove.F7.LeafGoCall
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf hiding GoArgs GoMem GoPost GuardArgs GuardMem GuardPost code code_eq_text g0 g1 g2 g3 g4 g5 g6 l0 l1 l10 l11 l12 l13 l2 l3 l4 l5 l6 l7 l8 l9 leafGoC leafGuardNC
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

theorem r_let {k : Nat} (hk : XInfixAt code k) (N : Nat)
    (ih : (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go"))
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ty w b : Nat) :
    (cuts2 (N + 1) x R ra t).Region ((leafGoC (N + 1)).Outcome 0 x R ra t) (.lt ty w b) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv, h1, h2, h3, d1, d2, d3, hfld1, hfld3⟩ :=
    hpre
  try simp only [Handle] at h1 h2 h3
  arm_setup
  have hix4 : x.e + 8 ≤ x.img.us.length := by
    have := (F2.Prove.F11.viewE_span himg.wf2 himg.arena hv).2
    first
      | (simp only [Node.units, Node.small, Node.words, Handle] at this; omega)
      | (simp [Node.units, Node.small, Node.words] at this; omega)
  try simp only [Handle] at hix4
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  refine call_go ih (c := ty) (by unfold AMem GoMem WalkCells; xent) (by xtgt) (by xstf) (by xstf) (by xstf)
    (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by arm_kept) hal' hlo' hSA' (by omega) himg d1 hbok hl0 hwb hs0
    hd0 (hpi0.pre h1) hlim hB h56 h532 h928 hW hWs ?_
  · uread (ConLecheX86.Prove.Store.u64At_pack hfld1 (by omega) (by omega)).1 8 2
  intro σ1 b1 ws1 hp1
  obtain ⟨hb1, hg1, hd1, hl1, hs1, hde1, hm1, hk1⟩ := hp1
  have hpi1 := hpi0.step h1 hg1 hm1 hk1
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  refine call_go ih (c := w) (by unfold AMem GoMem WalkCells; xent) (by xtgt) (by xstf) (by xstf) (by xstf)
    (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by arm_kept) hal' hlo' hSA' (by omega) himg d2 hb1 hl1 hwb hs1
    hde1 (hpi1.pre h2) hlim hB h56 h532 h928 hW hWs ?_
  · uread (show x.img.us.getD (x.e + 3) 0 = BitVec.ofNat 32 w from (ConLecheX86.Prove.Store.u64At_pack hfld1 (by omega) (by omega)).2) 12 3
  intro σ2 b2 ws2 hp2
  obtain ⟨hb2, hg2, hd2, hl2, hs2, hde2, hm2, hk2⟩ := hp2
  have hpi2 := hpi1.step h2 hg2 hm2 hk2
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  refine call_go ih (c := b) (by unfold AMem GoMem WalkCells; xent) (by xtgt) (by xstf) (by xstf) (by xstf)
    (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by arm_kept) hal' hlo' hSA' (by omega) himg d3 hb2 hl2 hwb hs2
    hde2 (hpi2.pre h3) hlim hB h56 h532 h928 hW hWs ?_
  · uread (ConLecheX86.Prove.Store.u64At_pack hfld3 (by omega) (by decide)).1 24 6
  intro σ3 b3 ws3 hp3
  obtain ⟨hb3, hg3, hd3, hl3, hs3, hde3, hm3, hk3⟩ := hp3
  have hpi3 := hpi2.step h3 hg3 hm3 hk3
  have hLf : Lf x.st x.e = Lf x.st ty ++ Lf x.st w ++ Lf x.st b := Lf_let_eq hfvT hv h1 h2 h3
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  xcut (Cut2.out b3 ws3)
  · refine ⟨by arm_regs, hstatic, post_of_par hpi3 hb3 ?_ ?_ hl3 hs3 hde3⟩
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => by simp [h]) (hg2.monoL fun l h => by simp [h]))
        (hg3.monoL fun l h => by simp [h])
    · rw [hLf]
      exact Done.append (Done.append (Done.mono hg3 (Done.mono hg2 hd1)) (Done.mono hg3 hd2)) hd3
  · rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
    simp only [AMem, GoMem, WalkCells]
    xsep hm

theorem r_type {k : Nat} (hk : XInfixAt code k) (N : Nat)
    (ih : (leafGoC N).Meets 0 (Kraken.Labels.label! "leaf_go"))
    (x : GoArgs) (R : SepProp) (ra : Int64) (t : MachineData) (i ty : Nat) (b1 : Blk) :
    (cuts2 (N + 1) x R ra t).Region ((leafGoC (N + 1)).Outcome 0 x R ra t) (.type i ty b1) := by
  xenter hk
  obtain ⟨⟨hsp, hbx, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, ⟨hv, hty, hdt, hfld, hi⟩, hb1, hg1, hd1⟩ :=
    hpre
  try simp only [Handle] at hty
  arm_setup
  have hix6 : x.e + 6 ≤ x.img.us.length := by
    have h1 := (F2.Prove.F11.viewE_span himg.wf2 himg.arena hv).2
    rw [ConLecheX86.Prove.Store.units_big rfl] at h1
    have h3 := ConLecheX86.Prove.F11.words_e_ge (.fvar i ty)
    simp only [Handle] at h1 h3 ⊢
    omega
  try simp only [Handle] at hix6
  have hpiG := hpi0.grow hg1
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  refine call_go ih (c := ty) (by unfold AMem GoMem WalkCells; xent) (by xtgt) (by xstf) (by xstf) (by xstf)
    (by xstf) ?_ (by xstf) (by xstf) (by xstf) (by arm_kept) hal' hlo' hSA' (by omega) himg hdt hb1 hl0 hwb hs0
    hd0 (hpiG.pre hty) hlim hB h56 h532 h928 hW hWs ?_
  · uread (show x.img.us.getD (x.e + 3) 0 = BitVec.ofNat 32 ty from (ConLecheX86.Prove.Store.u64At_pack hfld hi (by omega)).2) 12 3
  intro σ2 b2 ws2 hp2
  obtain ⟨hb2, hg2, hd2, hl2, hs2, hde2, hm2, hk2⟩ := hp2
  have hpi2 := hpiG.step hty hg2 hm2 hk2
  have hLf : Lf x.st x.e = x.e :: Lf x.st ty := Lf_fvar_eq hfvT hv hty
  simp only [AMem, GoMem, WalkCells]
  xrun hk
  xcut (Cut2.out b2 ws2)
  · refine ⟨by arm_regs, hstatic, post_of_par hpi2 hb2 ?_ ?_ hl2 hs2 hde2⟩
    · rw [hLf]
      exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.trans (hg1.monoL fun l h => by simp at h; simp [h]) (hg2.monoL fun l h => by simp [h])
    · rw [hLf]; exact Done.cons (Done.mono hg2 hd1) hd2
  · rw [armMem_eq hsp, ← h14, ← h15, ← hbp]
    simp only [AMem, GoMem, WalkCells]
    xsep hm

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
