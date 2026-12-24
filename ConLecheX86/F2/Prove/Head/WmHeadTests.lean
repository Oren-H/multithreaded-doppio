import ConLecheX86.F2.Prove.Head.WmHeadSeam
import ConLecheX86.F2.Prove.F7.StepHeadBFacts
import ConLecheX86.F2.Prove.F7.StepHead2Base
import ConLecheX86.F2.Prove.F7.StepRec
import ConLecheX86.Hand.Prove.Env.FindInline

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open X86WP (XHost XInfixAt)
open ConLecheX86.Model ConLecheX86.Prove.Store
open ConLecheX86.Link.Head
open ConLecheX86.Prove.F7 (KSig KnotWords cStackSlack fuelTop LiveE resOH)
open ConLecheX86.F2.Prove.F7

namespace ConLecheX86.F2.Prove.Head.WmHead

/-- The last test: as many levels as the definition has names. -/
def h5c : Program := ⸨prog|
  movl 12(%r15,%rax,4), %r10d
  movl 12(%r9), %edx
  movl (%r8,%rdx,8), %edx
  cmpq %rdx, 8(%r15,%r10,4)
  jne wm_head__close
  movl %eax, %edi
  callq const_val_at
  cmpw $0, 2(%r15,%rax,4)
  jne wm_head__close
  movl %eax, %edi
  movq %r13, %rsi
  xorl %edx, %edx
  leaq 80(%rbp), %rcx
  subq %r13, %rcx
  shrq $2, %rcx
  subq 88(%rbp), %rcx
  callq mk_app_n
  movl %eax, %edi
  xorl %esi, %esi
  movq 0(%rbp), %rdx
  addq 80(%rbp), %rdx
  callq whnf_core
  cmpw $0, 2(%r15,%rax,4)
  jne wm_head__close
  movl %eax, %r12d
  movq 88(%rbp), %rcx
  leaq 80(%rbp), %r13
  shlq $2, %rcx
  subq %rcx, %r13
  movq %r13, %rsi⸩

/-- `testb $24` of a name's flags: an operation on numbers has the number 8 or more. -/
theorem flags24 (w : BitVec 32) : (BitVec.setWidth 8 w &&& 24#8 = 0#8) ↔ ¬ 8 ≤ w.toNat % 32 := by
  have h : ∀ b : BitVec 8, (b &&& 24#8 = 0#8) ↔ ¬ 8 ≤ b.toNat % 32 := by decide
  rw [h, BitVec.toNat_setWidth]
  rw [show w.toNat % 2 ^ 8 % 32 = w.toNat % 32 by omega]

/-- A name whose word is not 0: the environment's own constant, its record at that word. -/
theorem found_base {st : Store} {V : EnvV} {img : StoreImg2} {e : ConLecheX86.Prove.Env.EnvImg} {n : Handle} {v : NodeN} (hr : ConLecheX86.F2.Prove.Env.EnvRep st V img e)
    (hn : st.node? n = some (.n v)) (h0 : (img.us.getD (n + 4) 0#32).toNat ≠ 0) :
    ∃ c, V.base.findH st n = some c ∧ ConLecheX86.Prove.Env.CRecOK e.ews e.et (img.us.getD (n + 4) 0#32).toNat c := by
  have hw : ConLecheX86.F2.Prove.Env.nw img.us n ≠ 0 := by rw [ConLecheX86.F2.Prove.Env.nw_toNat]; exact h0
  obtain ⟨hiff, hk⟩ := hr.word n v hn
  have hd : st.declOf n ≠ 0 := fun h => hw (hiff.mp h)
  obtain ⟨k, hk1⟩ : ∃ k, st.declOf n = k + 1 := ⟨st.declOf n - 1, by omega⟩
  have hoff := hk k hk1
  have hklt : k < V.base.consts.size := by
    have := (List.getElem?_eq_some_iff.mp hoff).1
    rw [hr.off_len] at this; exact this
  obtain ⟨c, hc⟩ : ∃ c, V.base.consts[k]? = some c := ⟨_, Array.getElem?_eq_getElem hklt⟩
  refine ⟨c, ?_, by rw [← ConLecheX86.F2.Prove.Env.nw_toNat]; exact hr.crec k c _ hc hoff⟩
  unfold EnvT.findH
  rw [hk1]
  exact hc

/-- The piece by the head's test. -/
theorem piece_of {fe : EnvV} {num : Handle → Nat} {st : Store} {E h : Handle} {as : List Handle} {m : Nat} (hs : headSpine st 8 E [] 0 = some (h, as, m)) (hl : as.length ≠ 0) :
    headPiece fe num st E = if headDefn fe num st h then some (h, as.take (as.length - m), as.drop (as.length - m)) else none := by
  unfold headPiece; rw [hs]; exact ite_eq_right hl

theorem piece_not {fe : EnvV} {num : Handle → Nat} {st : Store} {E h : Handle} {as : List Handle} {m : Nat} (hs : headSpine st 8 E [] 0 = some (h, as, m))
    (hd : headDefn fe num st h = false) : headPiece fe num st E = none := by
  by_cases hl : as.length = 0
  · unfold headPiece; rw [hs]; exact ite_eq_left hl
  · rw [piece_of hs hl, hd]; rfl

/-- A head that is no constant. -/
theorem defn_nonconst {fe : EnvV} {num : Handle → Nat} {st : Store} {h : Handle} {v : NodeE} (hv : st.viewE? h = some v) (hn : ∀ nm us, v ≠ .const nm us) : headDefn fe num st h = false := by
  unfold headDefn; rw [hv]; cases v <;> first | rfl | exact absurd rfl (hn _ _)

/-- An operation on numbers. -/
theorem defn_num {fe : EnvV} {num : Handle → Nat} {st : Store} {h nm us : Handle} (hv : st.viewE? h = some (.const nm us)) (h8 : 8 ≤ num nm) : headDefn fe num st h = false := by
  unfold headDefn; rw [hv]; exact ite_eq_left h8

/-- What the environment's own table says of the name decides. -/
theorem defn_find {fe : EnvV} {num : Handle → Nat} {st : Store} {h nm us : Handle} (hv : st.viewE? h = some (.const nm us)) (h8 : ¬ 8 ≤ num nm) :
    headDefn fe num st h = match fe.base.findH st nm with | some (.defnInfo cv _ _) => decide (st.lsLen? us = some cv.lps.length) | _ => false := by
  unfold headDefn; rw [hv]; exact ite_eq_right h8

section

variable [XHost] {W : KView} (K : EnvV → Nat → Bool → KnotH) (num : EnvV → Handle → Nat)

set_option maxHeartbeats 1600000 in
theorem tests_count {X : MachineData → Prop} {Y : Int64 → MachineData → Prop} {s : MachineData} {us : List (BitVec 32)} {ews : List (BitVec 64)} {eb rW : BitVec 64} {F : SepProp}
    {h o p a L ls : Nat} (hax : s.regs.rax.toBitVec.toNat = h) (hh : h + 3 < us.length) (hls : us.getD (h + 3) 0#32 = BitVec.ofNat 32 ls) (hls32 : ls < 2 ^ 32)
    (hls3 : ls + 3 < us.length) (hL : u64At us (ls + 2) = BitVec.ofNat 64 L) (hL2 : L < 2 ^ 33)
    (hr8 : s.regs.r8.toBitVec = eb) (hr9 : s.regs.r9.toBitVec = eb + rW * 8#64) (hrW : rW.toNat = o) (ho : o + 6 ≤ ews.length) (ho32 : o < 2 ^ 32)
    (hp : fld (ews.getD (o + 1) 0#64) 32 32 = p) (hp32 : p < 2 ^ 32) (hpl : p + 1 ≤ ews.length) (hc : fld (ews.getD p 0#64) 0 32 = a) (ha : a < 2 ^ 32)
    (hB : RdOK s.regs.r15.toBitVec (4 * us.length)) (hE : RdOK eb (8 * ews.length))
    (hclose : ∀ q : MachineData, L ≠ a → q.regs.rbx = s.regs.rbx → q.regs.r12 = s.regs.r12 → q.regs.rsp = s.regs.rsp → q.regs.rbp = s.regs.rbp → q.df = s.df → q.regs.r14 = s.regs.r14 →
      q.regs.r15 = s.regs.r15 → ExitS Y (Kraken.Labels.label! "wm_head__close") q (Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec us ∗ (eb ↦₆₄* ews) ∗ F)))
    (hrest : ∀ q : MachineData, L = a → q.regs.rbx = s.regs.rbx → q.regs.r12 = s.regs.r12 → q.regs.rsp = s.regs.rsp → q.regs.rbp = s.regs.rbp → q.df = s.df → q.regs.r14 = s.regs.r14 →
      q.regs.r15 = s.regs.r15 → q.regs.rax = s.regs.rax → q.regs.r13 = s.regs.r13 → wpS h5b X Y q (Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec us ∗ (eb ↦₆₄* ews) ∗ F))) :
    wpS h5c X Y s (Satisfies (X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec us ∗ (eb ↦₆₄* ews) ∗ F)) := by
  have hb3 : s.regs.rax.toBitVec.toNat + 3 < us.length := by rw [hax]; exact hh
  have hru : (BitVec.setWidth 64 (us.getD (s.regs.rax.toBitVec.toNat + 3) 0#32)).toNat = ls := by
    rw [hax, hls, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  unfold h5c
  xstep 2
  generalize BitVec.setWidth 64 (us.getD (s.regs.rax.toBitVec.toNat + 3) 0#32) = rU at hru ⊢
  have e8 : s.regs.r8 = { toBitVec := eb } := by rw [← hr8]
  have e9 : s.regs.r9 = { toBitVec := eb + rW * 8#64 } := by rw [← hr9]
  rw [e8, e9]
  xstep 1
  have hp64 : (BitVec.ofNat 64 p).toNat = p := by simp only [BitVec.toNat_ofNat]; omega
  rw [ConLecheX86.F2.Prove.F7.Step.ha_hi32_read (ws := ews) (j := o + 1) (by rw [hrW]) rfl, hp]
  xstep 1
  rw [ConLecheX86.F2.Prove.F7.Step.ha_lo32_read (ws := ews) (j := p) (by
    rw [BitVec.toNat_mul, hp64, BitVec.toNat_ofNat]; omega), hc]
  xstep 1
  rw [hru, hL]
  xstep 1
  · rename_i hc
    have hne : L ≠ a := fun e => by rw [e] at hc; simp at hc
    exact hclose _ hne rfl rfl rfl rfl rfl rfl rfl
  · rename_i hc
    have heq : L = a := by
      have h1 : BitVec.ofNat 64 L = BitVec.ofNat 64 a := by simpa using hc
      have h2 := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofNat] at h2
      omega
    exact hrest _ heq rfl rfl rfl rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 4000000 in
/-- **The tests of `wm_head__head`**, for every way on. -/
theorem head_tests (hN : NumOK W num) {n : Nat} {y : KArgs (KView.withEnv W) HA} {R : SepProp} {ra : Int64} {t : MachineData} {b : BitVec 64} {g : HG W} {Q E : Handle}
    {ts vs : List Handle} {h : Handle} {as : List Handle} {m : Nat} {s : MachineData} {X : MachineData → Prop} {Y : Int64 → MachineData → Prop}
    (hC : Core n y t b g s) (hO : Open y g Q ts vs E s) (hl : LiveE g.σ.store h) (hs : headSpine g.σ.store 8 E [] 0 = some (h, as, m))
    (hax : s.regs.rax.toBitVec.toNat = h) (hcx : s.regs.rcx.toBitVec.toNat = as.length) (hr8 : s.regs.r8.toBitVec.toNat = m)
    (hclose : ∀ (q : MachineData) (P : DataMem → Prop), Core n y t b { g with w88 := BitVec.ofNat 64 m } q → Open y { g with w88 := BitVec.ofNat 64 m } Q ts vs E q →
      headPiece y.fe (num y.fe) g.σ.store E = none → (∀ mm, P mm → mm ⊨ HMem y R ra t b { g with w88 := BitVec.ofNat 64 m }) → ExitS Y (Kraken.Labels.label! "wm_head__close") q P)
    (hrest : ∀ (q : MachineData) (nm us : Handle) (cv : CValH) (val : Handle) (hint : ConLeche.ReducibilityHint), Core n y t b { g with w88 := BitVec.ofNat 64 m } q →
      Open y { g with w88 := BitVec.ofNat 64 m } Q ts vs E q → q.regs.rax.toBitVec.toNat = h → q.regs.r13 = s.regs.r13 → Piece num y g E h as m nm us cv val hint →
      wpS h5b X Y q (Satisfies (HMem y R ra t b { g with w88 := BitVec.ofNat 64 m }))) :
    wpS h5 X Y s (Satisfies (HMem y R ra t b g)) := by
  have hok := hC.rep.1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hl
  have hb15 : s.regs.r15.toBitVec = y.B := by rw [hC.r15]; exact hC.ent.h15
  have hb14 : s.regs.r14.toBitVec = y.S := by rw [hC.r14]; exact hC.ent.h14
  have hacc := hC.ent.acc.of_geom hC.geom
  have hB : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := hb15 ▸ hacc.1.2.1
  have hBr : RdOK s.regs.r15.toBitVec (4 * g.x.img.us.length) := hB
  have hwb : WrOK s.regs.rbp.toBitVec 136 := by rw [hC.rbp]; exact hC.wr
  obtain ⟨htag, hfl1, hh1, hh2, hh32⟩ := F2.Prove.F5.Spine.live_facts hok hv
  have hb : s.regs.rax.toBitVec.toNat + 2 < g.x.img.us.length := by rw [hax]; omega
  have hr8' : s.regs.r8.toBitVec = BitVec.ofNat 64 m := by rw [← hr8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [HMem_rbp hC.rbp]
  simp only [HMem, KCells, StoreCells2, Loc]
  rw [← hb15]
  have hC' : Core n y t b { g with w88 := BitVec.ofNat 64 m } s := hC.words hC.l48 g.w8 g.w80 (BitVec.ofNat 64 m)
  unfold h5
  xstep 4
  ·
    rename_i h0
    have hl0 : as.length = 0 := by rw [← hcx, h0]; rfl
    refine hclose _ _ (hC'.same rfl rfl (by first | rfl | exact hC.df) rfl rfl) (hO.words g.L48 g.w8 (BitVec.ofNat 64 m) rfl rfl) (by unfold headPiece; rw [hs]; exact ite_eq_left hl0) fun mm hmm => ?_
    rw [HMem_rbp hC.rbp]
    simp only [HMem, KCells, StoreCells2, Loc]
    rw [← hb15, ← hr8']
    xsep hmm
  rename_i h0
  have hl0 : as.length ≠ 0 := fun e => by
    have h1 : s.regs.rcx.toBitVec = 0#64 := BitVec.eq_of_toNat_eq (hcx.trans e)
    rw [h1] at h0; simp at h0
  xstep 2
  ·
    rename_i h4
    rw [hax] at h4
    have hnc : tagOf (.e v) ≠ 4 := ConLecheX86.F2.Prove.F7.Step.tag8_ne hok.arena hv h4
    refine hclose _ _ (hC'.same rfl rfl (by first | rfl | exact hC.df) rfl rfl) (hO.words g.L48 g.w8 (BitVec.ofNat 64 m) rfl rfl) (piece_not hs (defn_nonconst hv (ConLecheX86.F2.Prove.F7.Step.hb_nonconst_of_tag hnc))) fun mm hmm => ?_
    rw [HMem_rbp hC.rbp]
    simp only [HMem, KCells, StoreCells2, Loc]
    rw [← hb15, ← hr8']
    xsep hmm
  rename_i h4
  rw [hax] at h4
  replace h4 := ConLecheX86.F2.Prove.F7.Step.tag8_eq hok.arena hv (by decide : 4 < 32) h4
  obtain ⟨nm, us, rfl⟩ := ConLecheX86.F2.Prove.F7.Step.hb_const_of_tag h4
  obtain ⟨⟨vn, hvn⟩, ⟨L, hL⟩, hnm32, hus32, hpk⟩ := ConLecheX86.F2.Prove.F7.Step.hb_viewE_const2 hok hv
  obtain ⟨hnmu, husu⟩ := ConLecheX86.F2.Prove.F7.Step.hb_pack_units hpk hnm32 hus32
  have hc8 : h + 8 ≤ g.x.img.us.length := by
    have hsp := (live_facts2 hok hv).2.2.2.1
    rwa [ConLecheX86.F2.Prove.F7.Step.hb_units_const] at hsp
  have hnw := ConLecheX86.F2.Prove.Env.name_word_lt_nat hok hvn
  xstep 1
  have hrd : (BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32)).toNat = nm := by
    rw [hax, hnmu, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  generalize BitVec.setWidth 64 (g.x.img.us.getD (s.regs.rax.toBitVec.toNat + 2) 0#32) = rN at hrd ⊢
  have hn5 : rN.toNat + 5 < g.x.img.us.length := by rw [hrd]; exact hnw
  have hnum := hN hC.rep nm vn hvn
  xstep 2
  ·
    rename_i h24
    rw [hrd] at h24
    have h8 : 8 ≤ num y.fe nm := hnum.mp (Decidable.byContradiction fun h => by rw [(flags24 _).mpr h] at h24; simp at h24)
    refine hclose _ _ (hC'.same rfl rfl (by first | rfl | exact hC.df) rfl rfl) (hO.words g.L48 g.w8 (BitVec.ofNat 64 m) rfl rfl) (piece_not hs (defn_num hv h8)) fun mm hmm => ?_
    rw [HMem_rbp hC.rbp]
    simp only [HMem, KCells, StoreCells2, Loc]
    rw [← hb15, ← hr8']
    xsep hmm
  rename_i h24
  rw [hrd] at h24
  have h8 : ¬ 8 ≤ num y.fe nm := fun h => (flags24 _).mp h24 (hnum.mpr h)
  have her : ConLecheX86.F2.Prove.Env.EnvRep g.σ.store y.fe g.x.img g.x.env := hC.rep.2.2.1.1
  have hrdEb : RdOK (s.regs.r14.toBitVec + 1248#64) 8 := by
    have hSt : RdOK s.regs.r14.toBitVec 4096 := by rw [hb14]; exact RdOK.of_wr hacc.1.1
    refine RdOK.within hSt ?_
    rw [X86WP.bv_add_sub_cancel_left]
    simp only [BitVec.toNat_ofNat]; omega
  rw [show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
  simp only [ConLecheX86.Prove.Env.EnvCells]
  rw [← hb14]
  have hdef := defn_find (fe := y.fe) (num := num y.fe) hv h8
  xstep 3
  ·
    rename_i h0
    rw [hrd] at h0
    have hf : y.fe.base.findH g.σ.store nm = none := ConLecheX86.F2.Prove.Env.findH_none her hvn (by rw [ConLecheX86.F2.Prove.Env.nw_toNat, h0]; rfl)
    rw [hf] at hdef
    refine hclose _ _ (hC'.same rfl rfl (by first | rfl | exact hC.df) rfl rfl) (hO.words g.L48 g.w8 (BitVec.ofNat 64 m) rfl rfl) (piece_not hs hdef) fun mm hmm => ?_
    rw [HMem_rbp hC.rbp]
    simp only [HMem, KCells, StoreCells2, Loc]
    rw [← hb15, ← hr8']
    rw [show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← hb14]
    xsep hmm
  rename_i h0
  rw [hrd] at h0
  obtain ⟨c, hfb, hok2⟩ := found_base her hvn (fun h => by
    rw [show g.x.img.us.getD (nm + 4) 0#32 = 0#32 from BitVec.eq_of_toNat_eq h] at h0; simp at h0)
  have hrw : (BitVec.setWidth 64 (g.x.img.us.getD (rN.toNat + 4) 0#32)).toNat = (g.x.img.us.getD (nm + 4) 0#32).toNat := by
    rw [hrd, BitVec.toNat_setWidth]; have := (g.x.img.us.getD (nm + 4) 0#32).isLt; omega
  generalize BitVec.setWidth 64 (g.x.img.us.getD (rN.toNat + 4) 0#32) = rW at hrw ⊢
  have ho32 := (g.x.img.us.getD (nm + 4) 0#32).isLt
  generalize (g.x.img.us.getD (nm + 4) 0#32).toNat = o at hok2 hrw ho32
  have hwE : RdOK g.x.env.eb (8 * g.x.env.ews.length) := RdOK.of_wr hacc.2.2.1.1
  have hle : o + 6 ≤ g.x.env.ews.length := Nat.le_trans hok2.1 her.et_le
  rw [hfb] at hdef
  xstep 4
  ·
    rename_i hk2
    rw [ConLecheX86.F2.Prove.F7.Step.idx8 hrw ho32, ConLecheX86.F2.Prove.F7.Step.byte8] at hk2
    have hk2' : fld (g.x.env.ews.getD o 0#64) 0 8 ≠ 2 := fun h => by rw [h] at hk2; exact absurd hk2 (by decide)
    have hnd := ConLecheX86.F2.Prove.F7.Step.ha_kind_ndefn hok2.2.2.2.2 hk2'
    have hdf : headDefn y.fe (num y.fe) g.σ.store h = false := by
      rw [hdef]; cases c <;> first | rfl | exact absurd rfl (hnd _ _ _)
    refine hclose _ _ (hC'.same rfl rfl (by first | rfl | exact hC.df) rfl rfl) (hO.words g.L48 g.w8 (BitVec.ofNat 64 m) rfl rfl) (piece_not hs hdf) fun mm hmm => ?_
    rw [HMem_rbp hC.rbp]
    simp only [HMem, KCells, StoreCells2, Loc]
    rw [← hb15, ← hr8']
    rw [show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← hb14]
    xsep hmm
  rename_i hk2
  rw [ConLecheX86.F2.Prove.F7.Step.idx8 hrw ho32, ConLecheX86.F2.Prove.F7.Step.byte8] at hk2
  have hk2' : fld (g.x.env.ews.getD o 0#64) 0 8 = 2 := (ConLecheX86.F2.Prove.F7.Step.ha_ofNat8_inj (ConLecheX86.F2.Prove.F7.Step.ha_fld_lt _ 0 8) (by decide)).mp hk2
  obtain ⟨cv, val, hint, p, rfl, hD⟩ := ConLecheX86.F2.Prove.F7.Step.rec_defn hok2 her.et_le hk2'
  obtain ⟨hlw, hlw2, hlw3⟩ := ConLecheX86.F2.Prove.F7.Step.hb_viewLs_len2 hok hL
  have hlw4 := ConLecheX86.F2.Prove.F7.Step.ha_viewLs_len_lt2 hok hL
  have hus3 : us + 3 < g.x.img.us.length := by omega
  have hLs : g.σ.store.lsLen? us = some L.length := by simp [Store.lsLen?, hL]
  have hp32 := hD.list_lt
  have hpl := hD.list_in
  have hlps32 := hD.count_lt
  rw [hLs] at hdef
  have hdef' : headDefn y.fe (num y.fe) g.σ.store h = decide (L.length = cv.lps.length) := hdef.trans (by simp)
  refine wp_ent (P' := X86WP.Heap.pointsToWords32 s.regs.r15.toBitVec g.x.img.us ∗ (g.x.env.eb ↦₆₄* g.x.env.ews) ∗ _) (by xent) ?_
  refine tests_count (us := g.x.img.us) (h := h) (o := o) (p := p) (a := cv.lps.length) (L := L.length) (ls := us) hax (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide) h) hc8) husu hus32 hus3 hlw hlw4 rfl rfl hrw hle ho32 hD.list hp32 hpl hD.count
    hlps32 hBr hwE (fun q hne q1 q2 q3 q4 q5 q6 q7 => ?_) (fun q heq q1 q2 q3 q4 q5 q6 q7 q8 q9 => ?_)
  ·
    refine hclose _ _ (hC'.same q3 q4 (q5.trans hC.df) q6 q7) (hO.words g.L48 g.w8 (BitVec.ofNat 64 m) q1 q2) (piece_not hs (hdef'.trans (decide_eq_false hne))) fun mm hmm => ?_
    rw [HMem_rbp hC.rbp]
    simp only [HMem, KCells, StoreCells2, Loc]
    rw [← hb15, ← hr8']
    rw [show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← hb14]
    xsep hmm
  ·
    have hd : headDefn y.fe (num y.fe) g.σ.store h = true := hdef'.trans (decide_eq_true heq)
    refine wp_ent (P' := HMem y R ra t b { g with w88 := BitVec.ofNat 64 m }) ?_ (hrest q nm us cv val hint (hC'.same q3 q4 (q5.trans hC.df) q6 q7)
      (hO.words g.L48 g.w8 (BitVec.ofNat 64 m) q1 q2) (by rw [q8]; exact hax) q9
      ⟨hl0, hv, h8, hfb, hLs.trans (congrArg some heq), (piece_of hs hl0).trans (by rw [hd]; rfl)⟩)
    rw [HMem_rbp hC.rbp]
    simp only [HMem, KCells, StoreCells2, Loc]
    rw [← hb15, ← hr8']
    rw [show (KView.withEnv W).envCells y.S s.regs.r15.toBitVec g.x.env = ConLecheX86.Prove.Env.EnvCells y.S g.x.env from rfl]
    simp only [ConLecheX86.Prove.Env.EnvCells]
    rw [← hb14]
    xent

/-- **The tests**, the first half of `r_head_of`. -/
theorem r_tests (hN : NumOK W num) (n : Nat) (y : KArgs (KView.withEnv W) HA) (R : SepProp) (ra : Int64) (t : MachineData) (b : BitVec 64) : HeadTests num n y R ra t b :=
  fun hC hO _ hl _ hs hax hcx hr8 hclose hrest => head_tests num hN hC hO hl hs hax hcx hr8 hclose hrest

end

end ConLecheX86.F2.Prove.Head.WmHead
