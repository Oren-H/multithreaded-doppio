import ConLecheX86.F2.Prove.F7.LeafMarkBProof

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Walk ConLecheX86.Prove.Exit

set_option linter.unusedVariables false

namespace ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProofB
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.F7 ConLecheX86.Prove.F7.IotaB

open ConLecheX86.Prove.F7.IotaB.Leaf
open ConLecheX86.F2.Prove.F7.IotaB.LeafB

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

theorem r_enter {k : Nat} (hk : XInfixAt ConLecheX86.F2.Prove.F7.LeafGuardBCode.code k) (N : Nat) (x : GoArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts3 N x R ra t).Region ((leafMarkC N).Outcome 0 x R ra t) .enter := by
  xenter hk
  obtain ⟨hsp, hsaved, h8c, hdf, hkept, hstatic0, hdi, hrax, hrcx, h10, h11⟩ := hpre
  obtain ⟨hargs, hacc, hal, hfvT⟩ := id hstatic0
  obtain ⟨hdit, heN, himg, hdec, hbok, hml, hwb, hst, hdead, hmemo, hlim, hr10, hr11, hmT, hr8, hc0⟩ := id hargs
  obtain ⟨hB, h56, h532, h928, hW, hWs, hSA⟩ := id hacc
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := id hsaved
  dsimp only [leafMarkC, leafGoC, MachineData.noMem] at hdit hB h56 h532 h928 hWs hSA hr10 hr11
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
  have he32 : x.e < 2 ^ 32 := by simp only [Handle]; omega
  have hrdiB : s.regs.rdi.toBitVec = BitVec.ofNat 64 x.e := by
    apply BitVec.eq_of_toNat_eq; rw [hdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hj := slotJ_lt x.e
  have hJ16 := slotJ16 x.e
  have hA : s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582912#64 = x.wbase + BitVec.ofNat 64 (16 * slotJ x.e) := by
    rw [h10, hr10, hrcx]; exact slotA_off x
  have hAw16 : WrOK (s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582912#64) 16 := by
    rw [hA]
    exact hW.within (by rw [off_eq' _ (by simp only [aWords, kWords] at hJ16; omega)]; omega)
  have hAw : WrOK (s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582912#64) 8 :=
    WrOK.within hAw16 (by rw [BitVec.sub_self]; decide)
  have hAw8 : WrOK (s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582920#64) 4 :=
    WrOK.within hAw16 (by
      rw [show s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582920#64 -
        (s.regs.r10.toBitVec + s.regs.rcx.toBitVec + 12582912#64) = 8#64 by bv_omega]; decide)
  clear hAw16
  have htag' : s.regs.rax.toBitVec.toNat % 256 = tagOf (.e v) := by
    rw [hrax, ConLecheX86.Prove.Store.toNat_hdrAtU]; exact htag
  have hr11' : BitVec.setWidth 32 s.regs.r11.toBitVec = x.gen := by rw [h11]; exact hr11
  have hregs : ∀ s' : MachineData, s'.regs.rsp.toBitVec = s.regs.rsp.toBitVec - 8#64 →
      s'.regs.rbx = s.regs.rdi → s'.regs.rbp = s.regs.rbp → s'.regs.r12 = s.regs.r12 → s'.regs.r13 = s.regs.r13 →
      s'.regs.r14 = s.regs.r14 → s'.regs.r15 = s.regs.r15 → s'.regs.r10 = s.regs.r10 →
      s'.regs.r11 = s.regs.r11 → s'.df = s.df → Kept s s' → ArmRegs x t s' := by
    intro s' a1 a2 a3 a4 a5 a6 a7 b1 b2 a8 a9
    exact ⟨by rw [a1, hsp], by rw [a2]; exact hdi, by rw [a3, hbp], by rw [a4, h12], by rw [a5, h13],
      by rw [a6, h14], by rw [a7, h15], by rw [b1, h10], by rw [b2, h11], by rw [a8, hdf], kept_trans hkept a9⟩
  simp only [GoMem, WalkCells]
  rw [← h14, ← h15, ← hsp, ← hbp]
  rw [slot_cells_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) x.mws (slotJ x.e) hA (by omega)]
  have h56s : RdOK (s.regs.r14.toBitVec + 56#64) 8 := by rw [h14]; exact h56
  xstep 3
  all_goals first
    | (xend
       exact go_end GiveUp.exhausted (by xn h14) (by xn h15) (by xn hdf)
         ⟨by xn hkept.1, by xn hkept.2.1, by xn hkept.2.2.1, by xn hkept.2.2.2⟩ (ConLecheX86.F2.Prove.F7.IotaB.LeafB.any_absorb (ConLecheX86.F2.Prove.F7.IotaB.LeafB.any_frame hm)))
    | skip
  have hg : s.regs.rsp.toBitVec.ult x.lim = false := by assumption
  have hg' : x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; rw [← hsp]; exact hg
  have hstatic : Static N x t := ⟨hargs, hacc, hal, hg', hfvT⟩
  have hlo16 : x.lo.toNat + 16 ≤ s.regs.rsp.toBitVec.toNat := by rw [hsp]; omega
  have hWst : WrOK (t.regs.rsp.toBitVec - BitVec.ofNat 64 16) (16 + 8) := (hSA.guard (slack := 16) (by omega)).2
  rw [← hsp] at hWst
  rw [ConLecheX86.Prove.Kept.Fresh.area_split16 hlo16]
  xrun hk
  · rename_i he
    obtain ⟨f, a, hb⟩ := bin_shape htag' (Or.inl rfl) he
    xcut (Cut3.two f a)
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, h8c, two_facts himg hv hb hdec⟩
    · simp only [ArmMem, GoMem, WalkCells, wsP]
      rw [← slot_join_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) x.mws (slotJ x.e) hA (by omega)]
      rw [← h14, ← h15, ← hsp, ← hbx, ← hbp]
      rw [hrdiB, hr11'] at hm
      xsep hm
  · rename_i he
    obtain ⟨i, ty, hvv⟩ := fvar_shape htag' he
    subst hvv
    xcut (Cut3.fvar i ty)
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, h8c, fvar_facts himg hv hdec⟩
    · simp only [ArmMem, GoMem, WalkCells, wsP]
      rw [← slot_join_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) x.mws (slotJ x.e) hA (by omega)]
      rw [← h14, ← h15, ← hsp, ← hbx, ← hbp]
      rw [hrdiB, hr11'] at hm
      xsep hm
  · rename_i he
    obtain ⟨f, a, hb⟩ := bin_shape htag' (Or.inr (Or.inl rfl)) he
    xcut (Cut3.two f a)
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, h8c, two_facts himg hv hb hdec⟩
    · simp only [ArmMem, GoMem, WalkCells, wsP]
      rw [← slot_join_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) x.mws (slotJ x.e) hA (by omega)]
      rw [← h14, ← h15, ← hsp, ← hbx, ← hbp]
      rw [hrdiB, hr11'] at hm
      xsep hm
  · rename_i he
    obtain ⟨f, a, hb⟩ := bin_shape htag' (Or.inr (Or.inr rfl)) he
    xcut (Cut3.two f a)
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, h8c, two_facts himg hv hb hdec⟩
    · simp only [ArmMem, GoMem, WalkCells, wsP]
      rw [← slot_join_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) x.mws (slotJ x.e) hA (by omega)]
      rw [← h14, ← h15, ← hsp, ← hbx, ← hbp]
      rw [hrdiB, hr11'] at hm
      xsep hm
  · rename_i he
    obtain ⟨ty, w, b, hvv⟩ := let_shape htag' he
    subst hvv
    xcut (Cut3.lt ty w b)
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, h8c, let_facts himg hv hdec⟩
    · simp only [ArmMem, GoMem, WalkCells, wsP]
      rw [← slot_join_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) x.mws (slotJ x.e) hA (by omega)]
      rw [← h14, ← h15, ← hsp, ← hbx, ← hbp]
      rw [hrdiB, hr11'] at hm
      xsep hm
  · rename_i he
    obtain ⟨sn, i, e', hvv⟩ := proj_shape htag' he
    subst hvv
    obtain ⟨⟨sn', i', hv', hfld, hsn⟩, hlt, hdc⟩ := proj_facts himg hv hdec he32
    have hix6 : x.e + 6 ≤ x.img.us.length := by
      have h1 := (F2.Prove.F11.viewE_span himg.wf2 himg.arena hv).2
      rw [ConLecheX86.Prove.Store.units_big rfl] at h1
      have h3 := ConLecheX86.Prove.F11.words_e_ge (.proj sn i e')
      simp only [Handle] at h1 h3 ⊢
      omega
    try simp only [Handle] at hlt
    xcut (Cut3.type e' [] x.b)
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, h8c, hc0, hlt, hdc, (ConLecheX86.Prove.Store.u64At_pack hfld hsn (by omega)).2, hix6, Lf_proj_eq hfvT hv hlt, hbok, ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, Done.nil _ _⟩
    · simp only [ArmMem, GoMem, WalkCells, wsP]
      rw [← slot_join_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) x.mws (slotJ x.e) hA (by omega)]
      rw [← h14, ← h15, ← hsp, ← hbx, ← hbp]
      rw [hrdiB, hr11'] at hm
      xsep hm
  · rename_i h5 h2 h6 h7 h8 ht11
    have hLf : Lf x.st x.e = [] := other_lf hv htag' h5 h6 h7 h2 h8 ht11
    obtain ⟨hl', hs', hd'⟩ := wsP_ok hml hst hdead
    obtain ⟨hmm, hka⟩ := (parInv0 hmemo hml (Nat.lt_trans he32 (by omega))).post (by rw [hLf]; exact Done.nil _ _)
    xcut (Cut3.out x.b (wsP x))
    · exact ⟨hregs _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩, hstatic, h8c, hbok, by rw [hLf]; exact ConLecheX86.Prove.F7.IotaB.Leaf.Grows.refl _ _ _, by rw [hLf]; exact Done.nil _ _,
        hl', hs', hd', hmm, hka⟩
    · simp only [ArmMem, GoMem, WalkCells, wsP]
      rw [← slot_join_at x.wbase (s.regs.r10.toBitVec + s.regs.rcx.toBitVec) x.mws (slotJ x.e) hA (by omega)]
      rw [← h14, ← h15, ← hsp, ← hbx, ← hbp]
      rw [hrdiB, hr11'] at hm
      xsep hm
  all_goals done

end ConLecheX86.F2.Prove.F7.IotaB.LeafMarkProofB
