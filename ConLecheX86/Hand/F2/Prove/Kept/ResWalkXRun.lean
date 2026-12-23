import X86WP.Loop.Tactic
import X86WP.Heap.Store
import ConLecheX86.Prove.Store.WordsAt
import ConLecheX86.Prove.Store.WordsSub
import ConLecheX86.F2.Prove.Kept.ResWalkLemmas
import ConLecheX86.Prove.Kept.Ret
import ConLecheX86.F2.Prove.Kept.ResWalkDefs
import ConLecheX86.Hand.F2.Prove.Kept.ResWalkX
import ConLecheX86.F2.Prove.Kept.ResWalkCode
import ConLecheX86.F2.Store.Facts2
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Store.LitView2
import ConLecheX86.F2.Store.Store2
import ConLecheX86.F2.Store.Views2
import ConLecheX86.F2.Gen.OpenIf

open Kraken.X64

open Kraken.X64.Parser
open ConLecheX86.Model ConLecheX86.Prove.Store
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Exit (GiveUpAt GiveUp)

namespace ConLecheX86.F2.Prove.Kept.Fresh.X
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Kept ConLecheX86.Prove.Kept.Fresh

inductive Cut
  | entry
  | two (f a : Nat)
  | lt (ty w b : Nat)
  | fvar (i ty : Nat)
  | const (c us : Nat)
  | proj (sn i e : Nat)
  | nat (w : Nat)
  | str (w : Nat)
  | mark (vis : HSet) (us : List (BitVec 32))
  | no (vis : HSet) (us : List (BitVec 32))
  | set
  | k1 (f a : Nat) (vis : HSet) (us : List (BitVec 32))

variable [XHost]

/-- **The contract of `res_walk_set`, X form** (the second entry: `res_walk` without its R-bit test), for entries with
`rsp < n`: `res_walk`'s contract with the argument `h` not in the R set `vis` (its F_NRES bit set). -/
def resWalkSetXB (n : Nat) : Contract RArgs :=
  { resWalkXB n with args := fun x t => (resWalkXB n).args x t ∧ x.vis.contains x.h = false }

/-- The registers at an arm (after `pushq %rbx; movq %rdi, %rbx`). -/
abbrev ArmRegs (x : RArgs) (t s : MachineData) : Prop :=
  s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 8#64 ∧ s.regs.rbx.toBitVec.toNat = x.h ∧
    s.regs.rbp = t.regs.rbp ∧ s.regs.r12 = t.regs.r12 ∧ s.regs.r13 = t.regs.r13 ∧ s.regs.r14 = t.regs.r14 ∧
    s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s

/-- The facts of the call that every arm keeps: the contract's arguments (but `rdi`) and access facts at the entry
`t`, the guard passed, `h` not visited, the entry's alignment. -/
abbrev Static (n : Nat) (x : RArgs) (t : MachineData) : Prop :=
  x.st.WF2 ∧ ArenaOK2 { x.st with res := x.vis } x.us ∧ NameOK x.st x.V x.us ∧ x.lit.getLsbD 0 = x.lN ∧
    (x.lit.getLsbD 1, x.lit.getLsbD 2) = x.lS ∧ (x.st.decodeE x.h).isSome = true ∧ x.lo.toNat + 16 ≤ x.lim.toNat ∧
    t.regs.rsp.toBitVec.toNat < n ∧ WrOK t.regs.r15.toBitVec (4 * x.us.length) ∧
    RdOK t.regs.r14.toBitVec 4096 ∧ StackArea x.lo t.regs.rsp.toBitVec ∧
    x.lim.toNat ≤ t.regs.rsp.toBitVec.toNat ∧ x.vis.contains x.h = false ∧ t.regs.rsp.toBitVec.toNat % 16 = 8

/-- The memory at an arm: the return cell, the saved `rbx`, the call's return slot, the walk's cells with the
words `ws` and the area below the slot, the frame. -/
def ArmMem (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) (ws : List (BitVec 32)) : SepProp :=
  (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ ((t.regs.rsp.toBitVec - 8#64) ↦₆₄ t.regs.rbx.toBitVec) ∗
    (memRegion (t.regs.rsp.toBitVec - 16#64) 8 ∗
      (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x ws (t.regs.rsp.toBitVec - 16#64) ∗ R))

def cuts (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab
    | .entry => "res_walk" | .two _ _ => "res_walk__two" | .lt _ _ _ => "res_walk__let"
    | .fvar _ _ => "res_walk__fvar" | .const _ _ => "res_walk__const" | .proj _ _ _ => "res_walk__proj"
    | .nat _ => "res_walk__nat" | .str _ => "res_walk__str" | .mark _ _ => "res_walk__mark"
    | .no _ _ => "res_walk__no" | .set => "res_walk_set" | .k1 _ _ _ _ => "res_walk__k1"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (resWalkXB n).args x s.noMem ∧ (resWalkXB n).acc x s.noMem
    | .two f a => fun s => ArmRegs x t s ∧ Static n x t ∧ (∃ v, x.st.viewE? x.h = some v ∧ Bin v f a) ∧
        f < x.h ∧ a < x.h ∧ (x.st.decodeE f).isSome ∧ (x.st.decodeE a).isSome ∧
        x.us.getD (x.h + 1) 0 = BitVec.ofNat 32 f ∧ x.us.getD (x.h + 2) 0 = BitVec.ofNat 32 a
    | .lt ty w b => fun s => ArmRegs x t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.letE ty w b) ∧
        ty < x.h ∧ w < x.h ∧ b < x.h ∧ (x.st.decodeE ty).isSome ∧ (x.st.decodeE w).isSome ∧
        (x.st.decodeE b).isSome ∧ x.us.getD (x.h + 2) 0 = BitVec.ofNat 32 ty ∧
        x.us.getD (x.h + 3) 0 = BitVec.ofNat 32 w ∧ x.us.getD (x.h + 6) 0 = BitVec.ofNat 32 b
    | .fvar i ty => fun s => ArmRegs x t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.fvar i ty) ∧
        ty < x.h ∧ (x.st.decodeE ty).isSome ∧ x.us.getD (x.h + 3) 0 = BitVec.ofNat 32 ty
    | .const c us => fun s => ArmRegs x t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.const c us) ∧
        c < x.h ∧ (x.st.decodeN c).isSome ∧ x.us.getD (x.h + 2) 0 = BitVec.ofNat 32 c
    | .proj sn i e => fun s => ArmRegs x t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.proj sn i e) ∧
        e < x.h ∧ sn < x.h ∧ (x.st.decodeN sn).isSome ∧ (x.st.decodeE e).isSome ∧
        x.us.getD (x.h + 2) 0 = BitVec.ofNat 32 sn ∧ x.us.getD (x.h + 3) 0 = BitVec.ofNat 32 e
    | .nat w => fun s => ArmRegs x t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.natLit w)
    | .str w => fun s => ArmRegs x t s ∧ Static n x t ∧ x.st.viewE? x.h = some (.strLit w) ∧
        x.us.getD (x.h + 3) 0#32 = (if w < byteMark then 0#32 else 1#32)
    | .mark vis ws => fun s => ArmRegs x t s ∧ Static n x t ∧ RwRes x true (vis.insert x.h) ∧
        ArenaOK2 { x.st with res := vis } ws ∧ FreshW x.st x.us ws
    | .no vis ws => fun s => ArmRegs x t s ∧ Static n x t ∧ RwRes x false vis ∧
        ArenaOK2 { x.st with res := vis } ws ∧ FreshW x.st x.us ws
    | .set => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        s.regs.rsp.toBitVec.toNat % 16 = 8 ∧ (resWalkSetXB n).args x s.noMem ∧ (resWalkXB n).acc x s.noMem
    | .k1 f a vis ws => fun s => ArmRegs x t s ∧ Static n x t ∧ (∃ v, x.st.viewE? x.h = some v ∧ Bin v f a) ∧
        f < x.h ∧ a < x.h ∧ (x.st.decodeE a).isSome ∧ ws.getD (x.h + 2) 0 = BitVec.ofNat 32 a ∧
        crGo { x.st with res := {} } x.V x.lN x.lS {} f x.vis = some (true, vis) ∧
        ArenaOK2 { x.st with res := vis } ws ∧ FreshW x.st x.us ws
  mem
    | .entry | .set => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ ((resWalkXB n).pre x t.noMem ∗ R))
    | .mark _ ws | .no _ ws | .k1 _ _ _ ws => fun _ => SepProp.Satisfies (ArmMem x R ra t ws)
    | _ => fun _ => SepProp.Satisfies (ArmMem x R ra t x.us)
  meas
    | .entry | .set => fun _ => 4
    | .two _ _ => fun _ => 3
    | .mark _ _ | .no _ _ => fun _ => 1
    | _ => fun _ => 2

omit [XHost] in
theorem any_frame {A R : SepProp} {m : Mem 64} (hm : m ⊨ A ∗ R) : m ⊨ anyHeap ∗ R :=
  Satisfies.mono (sepConj_mono_left (entails_anyHeap _)) hm

omit [XHost] in
theorem any_absorb {A R : SepProp} {m : Mem 64} (hm : m ⊨ anyHeap ∗ (A ∗ R)) : m ⊨ anyHeap ∗ R := by
  rw [← sepConj_assoc] at hm; exact any_frame hm

/-- A give-up of the walk: its end. -/
theorem rw_end {n : Nat} {x : RArgs} {R : SepProp} {ra : Int64} {t st : MachineData} {a : Int64} (ha : GiveUp a)
    (hx : a = Kraken.Labels.label! "cl_exhausted")
    (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15) (hdf : st.df = false) (hkept : Kept t st)
    (hm : st.dmem ⊨ anyHeap ∗ R) : (resWalkXB n).Outcome 0 x R ra t ⟨st, a⟩ :=
  Or.inr ⟨⟨⟨ha, h14, h15, hdf, hkept⟩, hx⟩, hm⟩

/-- A return of the walk with the answer `b`, the R set `vis'` and the words `ws'`. -/
theorem rw_ret {n : Nat} {x : RArgs} {R : SepProp} {ra : Int64} {t st : MachineData} (b : Bool) (vis' : HSet)
    (ws' : List (BitVec 32))
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hφ : RwRes x b vis' ∧ st.regs.rax.toBitVec = (if b then 1#64 else 0#64) ∧
      ArenaOK2 { x.st with res := vis' } ws' ∧ FreshW x.st x.us ws')
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x ws' t.regs.rsp.toBitVec ∗ R)) :
    (resWalkXB n).Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine ConLecheX86.Prove.Kept.leaf_ret (P := (resWalkXB n).post x t.noMem st.noMem) rfl hrsp hdf hsaved hkept
    trivial ?_
  rw [memRegion_zero, SepProp.emp_sepConj]
  refine Satisfies.mono (sepConj_mono_right (sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right (b, vis', ws') (SepProp.pure_intro hφ)

theorem r_entry {k : Nat} (hk : XInfixAt rwCode k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨hdi, hwf, har, hname, hl0, hl1, hdec, hlim, hn⟩, ⟨hwB, hrS, hstk⟩⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [show (resWalkXB n).pre x t.noMem =
    rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.us t.regs.rsp.toBitVec from rfl]
  simp only [rwCells]
  rw [← h14, ← h15, ← hsp]
  simp only at hdi hn hwB hrS hstk
  obtain ⟨v, hv⟩ := viewE_of_decodeE hdec
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hhdr, hfld⟩ := har.node x.h ent hent
  have hhdr' : HdrOK (hdrAt x.us s.regs.rdi.toBitVec.toNat) ent.node ent.hdr (x.vis.contains x.h) := by
    rw [hdi]; exact hhdr
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  simp only [Handle] at hs1 hs2
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hw3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := RdOK.of_wr hwB
  have hS : RdOK s.regs.r14.toBitVec 4096 := hrS
  have hh : x.h + 3 ≤ x.us.length := by simp only [Handle]; omega
  have hh' : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by simp only [Handle] at *; omega
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  simp only [Handle] at hh hh32
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.guard (slack := 0) (by have := hstk.1; omega)
    simpa using this.1
  xrun hk
  ·
    xend
    exact rw_end GiveUp.exhausted rfl h14 h15 hdf hkept (any_absorb (any_frame hm))
  ·
    rename_i hg _ hbit
    have hg' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have hnv : x.vis.contains x.h = false := by
      cases hc : x.vis.contains x.h
      · rfl
      · exact absurd ((nres_clear2 hhdr').mpr hc) (beq_eq_false_iff_ne.mp hbit)
    have hst16 := hstk.guard (slack := 16) (by omega)
    have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 :=
      hst16.2.within (by
        have := s.regs.rsp.toBitVec.isLt
        rw [show s.regs.rsp.toBitVec - 8#64 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) = 8#64 by bv_omega]
        decide)
    have hstatic : Static n x t :=
      ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hsp ▸ hn, h15 ▸ hwB, h14 ▸ hrS, hsp ▸ hstk, hsp ▸ hg', hnv,
        hsp ▸ hal⟩
    rw [area_split16 (by omega)]
    xrun hk
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 5) (by decide) htag
      rw [hentv] at ht
      obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv (Or.inl rfl) hdec
      xcut (Cut.two f a)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, ⟨_, hv, Or.inl rfl⟩, hf, ha, hdf', hda, hfld⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 4) (by decide) htag
      rw [hentv] at ht
      obtain ⟨c, us, rfl⟩ : ∃ c us, v = .const c us := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨hc, hdn⟩ := dec_const hv hdec
      xcut (Cut.const c us)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv, hc, hdn,
          u64At_lo_pack hfld (by simp only [Handle] at hc; omega)⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 6) (by decide) htag
      rw [hentv] at ht
      obtain ⟨f, a, rfl⟩ : ∃ f a, v = .lam f a := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv (Or.inr (Or.inl rfl)) hdec
      xcut (Cut.two f a)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, ⟨_, hv, Or.inr (Or.inl rfl)⟩, hf, ha, hdf', hda, hfld⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 7) (by decide) htag
      rw [hentv] at ht
      obtain ⟨f, a, rfl⟩ : ∃ f a, v = .forallE f a := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv (Or.inr (Or.inr rfl)) hdec
      xcut (Cut.two f a)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, ⟨_, hv, Or.inr (Or.inr rfl)⟩, hf, ha, hdf', hda, hfld⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 2) (by decide) htag
      rw [hentv] at ht
      obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨hty, hdt⟩ := dec_fvar hv hdec
      have hi : i < 2 ^ 32 := by
        have := hwf.fits x.h ent hent
        rw [hentv] at this
        simpa [Node.fits] using this
      xcut (Cut.fvar i ty)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv, hty, hdt,
          (u64At_pack hfld hi (by simp only [Handle] at hty; omega)).2⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 11) (by decide) htag
      rw [hentv] at ht
      obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨he, hsn, hdn, hde⟩ := dec_proj hv hdec
      xcut (Cut.proj sn i e)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv, he, hsn, hdn, hde,
          (u64At_pack hfld.1 (by simp only [Handle] at hsn; omega) (by simp only [Handle] at he; omega)).1,
          (u64At_pack hfld.1 (by simp only [Handle] at hsn; omega) (by simp only [Handle] at he; omega)).2⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 8) (by decide) htag
      rw [hentv] at ht
      obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨h1, h2, h3, d1, d2, d3⟩ := dec_let hv hdec
      xcut (Cut.lt ty w b)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv, h1, h2, h3, d1, d2, d3,
          (u64At_pack hfld.1 (by simp only [Handle] at h1; omega) (by simp only [Handle] at h2; omega)).1,
          (u64At_pack hfld.1 (by simp only [Handle] at h1; omega) (by simp only [Handle] at h2; omega)).2,
          u64At_lo_pack hfld.2 (by simp only [Handle] at h3; omega)⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 9) (by decide) htag
      rw [hentv] at ht
      obtain ⟨w, rfl⟩ : ∃ w, v = .natLit w := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      xcut (Cut.nat w)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 10) (by decide) htag
      rw [hentv] at ht
      obtain ⟨w, rfl⟩ : ∃ w, v = .strLit w := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      xcut (Cut.str w)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv,
          ConLecheX86.F2.Store.lit_hi hfld (ConLecheX86.F2.Store.lit_bounds hwf hv).2.2⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 1) (by decide) htag
      rw [hentv] at ht
      obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      xcut (Cut.mark x.vis x.us)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, crGo_bvar (st := { x.st with res := {} }) hnv hv, har, FreshW.refl _ _⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 3) (by decide) htag
      rw [hentv] at ht
      obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      xcut (Cut.mark x.vis x.us)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, crGo_sort (st := { x.st with res := {} }) hnv hv, har, FreshW.refl _ _⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · xend
      exact rw_end GiveUp.exhausted rfl h14 h15 hdf hkept (any_absorb (any_absorb (any_frame hm)))
  ·
    rename_i hbit
    have hin : x.vis.contains x.h = true := (nres_clear2 hhdr').mp hbit
    xend
    refine rw_ret true x.vis x.us ?_ hdf ⟨hbx, hbp, h12, h13, h14, h15⟩ hkept
      ⟨crGo_vis hin, rfl, har, FreshW.refl _ _⟩ ?_
    · show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]
    · simp only [rwCells]
      rw [← hsp, ← h14, ← h15]
      xsep hm

/-- **`res_walk_set`'s region**: the stack guard, `pushq %rbx`, the tag dispatch (`res_walk__two` for tag 5, the
byte tests of tags 5, 6, 7 to `res_walk__two`, the rest through `res_walk__t1`), as `r_entry` past its R-bit test; `h` is not in the R set by the contract. -/
theorem r_set {k : Nat} (hk : XInfixAt rwCode k) (n : Nat) (x : RArgs) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts n x R ra t).Region ((resWalkXB n).Outcome 0 x R ra t) .set := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, hal, ⟨⟨hdi, hwf, har, hname, hl0, hl1, hdec, hlim, hn⟩, hnv⟩, ⟨hwB, hrS, hstk⟩⟩ := hpre
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [show (resWalkXB n).pre x t.noMem =
    rwCells t.regs.r15.toBitVec t.regs.r14.toBitVec x x.us t.regs.rsp.toBitVec from rfl]
  simp only [rwCells]
  rw [← h14, ← h15, ← hsp]
  simp only at hdi hn hwB hrS hstk
  obtain ⟨v, hv⟩ := viewE_of_decodeE hdec
  obtain ⟨ent, hent, hentv⟩ := nodes_of_viewE hv
  obtain ⟨hhdr, hfld⟩ := har.node x.h ent hent
  have hhdr' : HdrOK (hdrAt x.us s.regs.rdi.toBitVec.toNat) ent.node ent.hdr (x.vis.contains x.h) := by
    rw [hdi]; exact hhdr
  obtain ⟨hs1, hs2⟩ := hwf.span x.h ent hent
  simp only [Handle] at hs1 hs2
  have hlen : x.us.length = x.st.cap := har.len
  have htop := hwf.top_le
  have hcap := hwf.cap_le
  have hw3 : 3 ≤ ent.node.units := by
    unfold Node.units; split
    · omega
    · have := ConLecheX86.Prove.Store.two_le_words ent.node; omega
  have hB : RdOK s.regs.r15.toBitVec (4 * x.us.length) := RdOK.of_wr hwB
  have hS : RdOK s.regs.r14.toBitVec 4096 := hrS
  have hh : x.h + 3 ≤ x.us.length := by simp only [Handle]; omega
  have hh' : s.regs.rdi.toBitVec.toNat + 2 < x.us.length := by simp only [Handle] at *; omega
  have hh32 : x.h < 2 ^ 32 := by simp only [Handle]; omega
  simp only [Handle] at hh hh32
  have hrR : RdOK s.regs.rsp.toBitVec 8 := by
    have := hstk.guard (slack := 0) (by have := hstk.1; omega)
    simpa using this.1
  xrun hk
  ·
    xend
    exact rw_end GiveUp.exhausted rfl h14 h15 hdf hkept (any_absorb (any_frame hm))
  ·
    rename_i hg
    have hg' : x.lim.toNat ≤ s.regs.rsp.toBitVec.toNat := by
      simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] at hg; exact hg
    have hst16 := hstk.guard (slack := 16) (by omega)
    have hw8 : WrOK (s.regs.rsp.toBitVec - 8#64) 8 :=
      hst16.2.within (by
        have := s.regs.rsp.toBitVec.isLt
        rw [show s.regs.rsp.toBitVec - 8#64 - (s.regs.rsp.toBitVec - BitVec.ofNat 64 16) = 8#64 by bv_omega]
        decide)
    have hstatic : Static n x t :=
      ⟨hwf, har, hname, hl0, hl1, hdec, hlim, hsp ▸ hn, h15 ▸ hwB, h14 ▸ hrS, hsp ▸ hstk, hsp ▸ hg', hnv,
        hsp ▸ hal⟩
    rw [area_split16 (by omega)]
    xrun hk
    · rename_i htag
      have ht := tag_of2b hhdr' (k := 5) (by decide) htag
      rw [hentv] at ht
      obtain ⟨f, a, rfl⟩ : ∃ f a, v = .app f a := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv (Or.inl rfl) hdec
      xcut (Cut.two f a)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, ⟨_, hv, Or.inl rfl⟩, hf, ha, hdf', hda, hfld⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2b hhdr' (k := 6) (by decide) htag
      rw [hentv] at ht
      obtain ⟨f, a, rfl⟩ : ∃ f a, v = .lam f a := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv (Or.inr (Or.inl rfl)) hdec
      xcut (Cut.two f a)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, ⟨_, hv, Or.inr (Or.inl rfl)⟩, hf, ha, hdf', hda, hfld⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2b hhdr' (k := 7) (by decide) htag
      rw [hentv] at ht
      obtain ⟨f, a, rfl⟩ : ∃ f a, v = .forallE f a := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨hf, ha, hdf', hda⟩ := dec_bin hv (Or.inr (Or.inr rfl)) hdec
      xcut (Cut.two f a)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, ⟨_, hv, Or.inr (Or.inr rfl)⟩, hf, ha, hdf', hda, hfld⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 4) (by decide) htag
      rw [hentv] at ht
      obtain ⟨c, us, rfl⟩ : ∃ c us, v = .const c us := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨hc, hdn⟩ := dec_const hv hdec
      xcut (Cut.const c us)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv, hc, hdn,
          u64At_lo_pack hfld (by simp only [Handle] at hc; omega)⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    ·
      rename_i htag
      exact absurd htag (tag_b_ne (k := 6) (by decide) (by assumption))
    ·
      rename_i htag
      exact absurd htag (tag_b_ne (k := 7) (by decide) (by assumption))
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 2) (by decide) htag
      rw [hentv] at ht
      obtain ⟨i, ty, rfl⟩ : ∃ i ty, v = .fvar i ty := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨hty, hdt⟩ := dec_fvar hv hdec
      have hi : i < 2 ^ 32 := by
        have := hwf.fits x.h ent hent
        rw [hentv] at this
        simpa [Node.fits] using this
      xcut (Cut.fvar i ty)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv, hty, hdt,
          (u64At_pack hfld hi (by simp only [Handle] at hty; omega)).2⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 11) (by decide) htag
      rw [hentv] at ht
      obtain ⟨sn, i, e, rfl⟩ : ∃ sn i e, v = .proj sn i e := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨he, hsn, hdn, hde⟩ := dec_proj hv hdec
      xcut (Cut.proj sn i e)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv, he, hsn, hdn, hde,
          (u64At_pack hfld.1 (by simp only [Handle] at hsn; omega) (by simp only [Handle] at he; omega)).1,
          (u64At_pack hfld.1 (by simp only [Handle] at hsn; omega) (by simp only [Handle] at he; omega)).2⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 8) (by decide) htag
      rw [hentv] at ht
      obtain ⟨ty, w, b, rfl⟩ : ∃ ty w b, v = .letE ty w b := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      obtain ⟨h1, h2, h3, d1, d2, d3⟩ := dec_let hv hdec
      xcut (Cut.lt ty w b)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv, h1, h2, h3, d1, d2, d3,
          (u64At_pack hfld.1 (by simp only [Handle] at h1; omega) (by simp only [Handle] at h2; omega)).1,
          (u64At_pack hfld.1 (by simp only [Handle] at h1; omega) (by simp only [Handle] at h2; omega)).2,
          u64At_lo_pack hfld.2 (by simp only [Handle] at h3; omega)⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 9) (by decide) htag
      rw [hentv] at ht
      obtain ⟨w, rfl⟩ : ∃ w, v = .natLit w := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      xcut (Cut.nat w)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 10) (by decide) htag
      rw [hentv] at ht
      obtain ⟨w, rfl⟩ : ∃ w, v = .strLit w := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      xcut (Cut.str w)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, hv,
          ConLecheX86.F2.Store.lit_hi hfld (ConLecheX86.F2.Store.lit_bounds hwf hv).2.2⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 1) (by decide) htag
      rw [hentv] at ht
      obtain ⟨i, rfl⟩ : ∃ i, v = .bvar i := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      xcut (Cut.mark x.vis x.us)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, crGo_bvar (st := { x.st with res := {} }) hnv hv, har, FreshW.refl _ _⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · rename_i htag
      have ht := tag_of2 hhdr' (k := 3) (by decide) htag
      rw [hentv] at ht
      obtain ⟨u, rfl⟩ : ∃ u, v = .sort u := by cases v <;> simp [tagOf] at ht ⊢
      rw [hentv] at hfld
      xcut (Cut.mark x.vis x.us)
      · exact ⟨⟨by show s.regs.rsp.toBitVec - 8#64 = _; rw [hsp], hdi, hbp, h12, h13, h14, h15, hdf, hkept⟩, hstatic, crGo_sort (st := { x.st with res := {} }) hnv hv, har, FreshW.refl _ _⟩
      · simp only [ArmMem, rwCells]; rw [← hsp, ← hbx, ← h14, ← h15]; xsep hm
    · xend
      exact rw_end GiveUp.exhausted rfl h14 h15 hdf hkept (any_absorb (any_absorb (any_frame hm)))

end ConLecheX86.F2.Prove.Kept.Fresh.X
