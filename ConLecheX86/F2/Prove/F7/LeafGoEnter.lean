import ConLecheX86.F2.Prove.F7.LeafGoProof
import ConLecheX86.F2.Prove.F11.WalkArena
import ConLecheX86.F2.Prove.F7.LeafGuardC
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.F2.Model2.Copy1
import ConLecheX86.F2.Prove.F11.DabsSpec
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit
open ConLecheX86.F2.Prove.Walk.Wn (NumSt NumOK NumCells NumAcc Place IsPlace oWn wnWords wnSlots keyP)
open ConLecheX86.F2.Prove.Walk.Wn.Key (Same SeenLE KeepA ParS putK Has)
open ConLecheX86.F2.Prove.F11 (KWalkCells)

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.Leaf

variable [XHost]

/-! ## The enter: the slot written, the pushes, the dispatch -/

omit [XHost] in
theorem setWidth8_eq' (w : BitVec 64) : BitVec.setWidth 8 w = BitVec.ofNat 8 (w.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]

omit [XHost] in
theorem bin_shape {v : NodeE} {w : BitVec 64} (ht : w.toNat % 256 = tagOf (.e v)) {c : BitVec 8}
    (hc : c = 5#8 ∨ c = 6#8 ∨ c = 7#8) (he : BitVec.setWidth 8 w = c) :
    ∃ f a, ConLecheX86.Prove.Kept.Fresh.Bin v f a := by
  rw [setWidth8_eq', ht] at he
  subst he
  cases v with
  | app f a => exact ⟨f, a, Or.inl rfl⟩
  | lam f a => exact ⟨f, a, Or.inr (Or.inl rfl)⟩
  | forallE f a => exact ⟨f, a, Or.inr (Or.inr rfl)⟩
  | _ => simp [tagOf] at hc

omit [XHost] in
theorem fvar_shape {v : NodeE} {w : BitVec 64} (ht : w.toNat % 256 = tagOf (.e v))
    (he : BitVec.setWidth 8 w = 2#8) : ∃ i ty, v = .fvar i ty := by
  rw [setWidth8_eq', ht] at he
  cases v with
  | fvar i ty => exact ⟨i, ty, rfl⟩
  | _ => simp [tagOf] at he

omit [XHost] in
theorem let_shape {v : NodeE} {w : BitVec 64} (ht : w.toNat % 256 = tagOf (.e v))
    (he : BitVec.setWidth 8 w = 8#8) : ∃ ty u b, v = .letE ty u b := by
  rw [setWidth8_eq', ht] at he
  cases v with
  | letE ty u b => exact ⟨ty, u, b, rfl⟩
  | _ => simp [tagOf] at he

omit [XHost] in
theorem proj_shape {v : NodeE} {w : BitVec 64} (ht : w.toNat % 256 = tagOf (.e v))
    (he : BitVec.setWidth 8 w = 11#8) : ∃ sn i e, v = .proj sn i e := by
  rw [setWidth8_eq', ht] at he
  cases v with
  | proj sn i e => exact ⟨sn, i, e, rfl⟩
  | _ => simp [tagOf] at he

omit [XHost] in
/-- No tag of a node with children or an fvar: no leaves. -/
theorem other_lf {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) {w : BitVec 64}
    (ht : w.toNat % 256 = tagOf (.e v))
    (h5 : (BitVec.setWidth 8 w == 5#8) = false) (h6 : (BitVec.setWidth 8 w == 6#8) = false)
    (h7 : (BitVec.setWidth 8 w == 7#8) = false) (h2 : (BitVec.setWidth 8 w == 2#8) = false)
    (h8 : (BitVec.setWidth 8 w == 8#8) = false) (h11 : (BitVec.setWidth 8 w == 11#8) = false) :
    Lf st h = [] := by
  rw [setWidth8_eq', ht] at h5 h6 h7 h2 h8 h11
  refine Lf_other hv ?_ ?_ ?_ ?_ ?_ ?_ <;> (intros; intro hh; subst hh; simp_all [tagOf])

omit [XHost] in
theorem fld_of {x : GoArgs} (himg : StoreImgOK2 x.st x.img) {v : NodeE} (hv : x.st.viewE? x.e = some v) :
    FieldsOK2 x.img.us x.e (.e v) ∧ (Node.e v).fits = true := by
  obtain ⟨ent, hent, hentv⟩ := ConLecheX86.Prove.Kept.Fresh.nodes_of_viewE hv
  have h1 := (himg.arena.node x.e ent hent).2
  have h2 := himg.wf2.fits x.e ent hent
  rw [hentv] at h1 h2
  exact ⟨h1, h2⟩

omit [XHost] in
theorem two_facts {x : GoArgs} (himg : StoreImgOK2 x.st x.img) {v : NodeE} (hv : x.st.viewE? x.e = some v)
    {f a : Nat} (hb : ConLecheX86.Prove.Kept.Fresh.Bin v f a) (hdec : (x.st.decodeE x.e).isSome = true) :
    (∃ v, x.st.viewE? x.e = some v ∧ ConLecheX86.Prove.Kept.Fresh.Bin v f a) ∧ f < x.e ∧ a < x.e ∧
      (x.st.decodeE f).isSome ∧ (x.st.decodeE a).isSome ∧
      (x.img.us.getD (x.e + 1) 0 = BitVec.ofNat 32 f ∧ x.img.us.getD (x.e + 2) 0 = BitVec.ofNat 32 a) := by
  obtain ⟨h1, h2, h3, h4⟩ := ConLecheX86.Prove.Kept.Fresh.dec_bin hv hb hdec
  have hf := (fld_of himg hv).1
  refine ⟨⟨v, hv, hb⟩, h1, h2, h3, h4, ?_⟩
  rcases hb with rfl | rfl | rfl <;> exact hf

omit [XHost] in
theorem let_facts {x : GoArgs} (himg : StoreImgOK2 x.st x.img) {ty w b : Nat}
    (hv : x.st.viewE? x.e = some (.letE ty w b)) (hdec : (x.st.decodeE x.e).isSome = true) :
    x.st.viewE? x.e = some (.letE ty w b) ∧
    ty < x.e ∧ w < x.e ∧ b < x.e ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE w).isSome ∧
        (x.st.decodeE b).isSome ∧ u64At x.img.us (x.e + 2) = pack ty w ∧
        u64At x.img.us (x.e + 6) = pack b 0 := by
  obtain ⟨h1, h2, h3, d1, d2, d3⟩ := ConLecheX86.Prove.Kept.Fresh.dec_let hv hdec
  have hf := (fld_of himg hv).1
  exact ⟨hv, h1, h2, h3, d1, d2, d3, hf.1, hf.2⟩

omit [XHost] in
theorem proj_facts {x : GoArgs} (himg : StoreImgOK2 x.st x.img) {sn i e' : Nat}
    (hv : x.st.viewE? x.e = some (.proj sn i e')) (hdec : (x.st.decodeE x.e).isSome = true)
    (he32 : x.e < 2 ^ 32) :
    (∃ sn i, x.st.viewE? x.e = some (.proj sn i e') ∧ u64At x.img.us (x.e + 2) = pack sn e' ∧ sn < 2 ^ 32) ∧
      e' < x.e ∧ (x.st.decodeE e').isSome := by
  obtain ⟨h1, h2, d1, d2⟩ := ConLecheX86.Prove.Kept.Fresh.dec_proj hv hdec
  have hf := (fld_of himg hv).1
  exact ⟨⟨sn, i, hv, hf.1, Nat.lt_trans h2 he32⟩, h1, d2⟩

omit [XHost] in
theorem fvar_facts {x : GoArgs} (himg : StoreImgOK2 x.st x.img) {i ty : Nat}
    (hv : x.st.viewE? x.e = some (.fvar i ty)) (hdec : (x.st.decodeE x.e).isSome = true) : FvarFacts x i ty := by
  obtain ⟨h1, d1⟩ := ConLecheX86.Prove.Kept.Fresh.dec_fvar hv hdec
  have hf := fld_of himg hv
  exact ⟨hv, h1, d1, hf.1, by simpa [Node.fits] using hf.2⟩

set_option hygiene false in
macro "enter_mem" : tactic => `(tactic| (
  simp only [ArmMem, GoMem, KWalkCells]
  rw [← h14, ← h15, ← hsp, ← hbx, ← hbp]
  xsep hm))

set_option hygiene false in
macro "enter_regs" : tactic => `(tactic| exact hregs _ rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩)

theorem r_enter {k : Nat} (hk : XInfixAt code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) (c1 : NumSt) (i : Place) :
    (cuts2 N x R ra t).Region (GoFin N x R ra t) (.enter c1 i) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hstatic0, hdi, hrcx, hrdx, htm⟩, hrax⟩ := hpre
  obtain ⟨hargs, hacc, hal, hfvT⟩ := id hstatic0
  obtain ⟨hdit, heN, hgp, hQd, hlo32, hmd⟩ := id hargs
  obtain ⟨himg, hdec, hbok, hok, hN1, hseen, hlim⟩ := id hgp
  obtain ⟨hB, hT4, hna, hWs, hWq, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  dsimp only [MachineData.noMem] at hdit hlo32 hB hT4 hna hWs hSA
  have hwf := himg.wf2
  have har := himg.arena
  have hlen := har.len
  obtain ⟨v, hv⟩ := ConLecheX86.Prove.Kept.Fresh.viewE_of_decodeE hdec
  obtain ⟨hs1, hs2⟩ := F2.Prove.F11.viewE_span hwf har hv
  try simp only [Handle] at hs1 hs2 hdi hdit heN
  have hw3 := ConLecheX86.Prove.F11.words_e_ge v
  have hwu := ConLecheX86.Model.Node.words_le_units (.e v)
  have htag := F2.Prove.F11.viewE_tag har hv
  have hcap := hwf.cap_le
  have he32 : x.e < 2 ^ 32 := by simp only [Handle]; lia
  have htag' : s.regs.rax.toBitVec.toNat % 256 = tagOf (.e v) := by
    rw [hrax, ConLecheX86.Prove.Store.toNat_hdrAtU]; exact htag
  have hregs : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 →
      s'.regs.rbx = s.regs.rdi → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.df = s.df → Kept s s' → ArmRegs x t s' := by
    intro s' a1 a2 a3 a4 a5 a6 a7 a8 a9
    exact ⟨by rw [a1, hsp], by rw [a2]; exact hdi, by rw [a3, hbp], by rw [a4, h12], by rw [a5, h13],
      by rw [a6, h14], by rw [a7, h15], by rw [a8, hdf], kept_trans hkept a9⟩
  have hna' : NumAcc s.regs.r14.toBitVec := by rw [h14]; exact hna
  have hpi : PSt x x.b (putK c1 i (keyP x.e 0 x.c.num) 1#32) := htm.put hN1 he32 1#32
  simp only [GoMem, KWalkCells]
  rw [← h14, ← h15, ← hsp, ← hbp]
  have h56s : RdOK (s.regs.r14.toBitVec + 56#64) 8 := by rw [h14]; exact RdOK.of_wr (hT4.sub 56 8 (by lia))
  xstep 3
  all_goals first
    | (xend
       exact go_end GiveUp.exhausted (by xn h14) (by xn h15) (by xn hdf)
         ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩ (frq_end (Leaf.any_absorb (Leaf.any_frame hm))))
    | skip
  have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  have hg' : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; rw [← hsp]; exact hg
  have hstatic : Static N x t := ⟨hargs, hacc, hal, hg', hfvT⟩
  have hlo16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; lia
  have hWst : WrOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) (16 + 8) := (hSA.guard (slack := 16) (by lia)).2
  rw [← hsp] at hWst
  rw [ConLecheX86.Prove.Kept.Fresh.area_split16 hlo16]
  refine wpS_mark (c := c1) (i := i) (F := ?F) (S := s.regs.r14.toBitVec) rfl htm.ok htm.place hrcx hna'.1 hna'.2.2 ?hF ?_
  case hF => xent
  rw [hrdx]
  generalize hc2 : putK c1 i (keyP x.e 0 x.c.num) 1#32 = c2 at hpi ⊢
  xrun hk
  · rename_i he
    obtain ⟨f, a, hb⟩ := bin_shape htag' (Or.inl rfl) he
    xcut (Cut2.two c2 f a)
    · exact ⟨by enter_regs, hstatic, hpi, two_facts himg hv hb hdec⟩
    · enter_mem
  · rename_i he
    obtain ⟨i, ty, hvv⟩ := fvar_shape htag' he
    subst hvv
    xcut (Cut2.fvar c2 i ty)
    · exact ⟨by enter_regs, hstatic, hpi, fvar_facts himg hv hdec⟩
    · enter_mem
  · rename_i he
    obtain ⟨f, a, hb⟩ := bin_shape htag' (Or.inr (Or.inl rfl)) he
    xcut (Cut2.two c2 f a)
    · exact ⟨by enter_regs, hstatic, hpi, two_facts himg hv hb hdec⟩
    · enter_mem
  · rename_i he
    obtain ⟨f, a, hb⟩ := bin_shape htag' (Or.inr (Or.inr rfl)) he
    xcut (Cut2.two c2 f a)
    · exact ⟨by enter_regs, hstatic, hpi, two_facts himg hv hb hdec⟩
    · enter_mem
  · rename_i he
    obtain ⟨ty, w, b, hvv⟩ := let_shape htag' he
    subst hvv
    xcut (Cut2.lt c2 ty w b)
    · exact ⟨by enter_regs, hstatic, hpi, let_facts himg hv hdec⟩
    · enter_mem
  · rename_i he
    obtain ⟨sn, i, e', hvv⟩ := proj_shape htag' he
    subst hvv
    xcut (Cut2.proj c2 e')
    · exact ⟨by enter_regs, hstatic, hpi, proj_facts himg hv hdec he32⟩
    · enter_mem
  · rename_i h5 h2 h6 h7 h8 ht11
    have hLf : Lf x.st x.e = [] := other_lf hv htag' h5 h6 h7 h2 h8 ht11
    xcut (Cut2.out x.b c2)
    · exact ⟨by enter_regs, hstatic, hpi.post hbok (by rw [hLf]; exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _) (by rw [hLf]; exact Done.nil _ _)⟩
    · enter_mem
  all_goals done

end ConLecheX86.F2.Prove.F7.IotaB.LeafGoProof
