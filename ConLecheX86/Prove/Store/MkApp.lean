import ConLecheX86.Prove.Store.MkAppCode
import ConLecheX86Text.InstRev3
import ConLecheX86.Prove.Store.Bits
import ConLecheX86.Prove.Store.Acc
import ConLecheX86.Prove.Store.WordsAt
import X86WP.Loop.Tactic

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Store

namespace ConLecheX86.Prove.Store.MkApp

/-- The ghost values of a call: the abstract store, its machine image, the two children. -/
structure Args where
  st : Store
  img : StoreImg
  f : Nat
  a : Nat

variable [XHost]

/-- The contract of `st_mk_app`. -/
def mkAppC : Contract Args where
  pre x t := StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img
  args x t := StoreImgOK x.st x.img ∧ (x.st.decodeE x.f).isSome ∧ (x.st.decodeE x.a).isSome ∧
    t.regs.rdi.toBitVec.toNat = x.f ∧ t.regs.rsi.toBitVec.toNat = x.a
  post x t s := ∃∗ st' : Store, ∃∗ img' : StoreImg,
    ⌜x.st.mkApp x.f x.a = some (s.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK st' img' ∧ Grow x.img img' ∧
      Fresh0 x.img img' s.regs.rax.toBitVec.toNat 2⌝ ∗
      StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img'
  ends _ t a s := a = Kraken.Labels.label! "cl_exhausted" ∧ s.regs.rsp = t.regs.rsp ∧
    s.regs.r14 = t.regs.r14 ∧ s.regs.r15 = t.regs.r15 ∧ s.df = false ∧ Kept t s
  acc x t := StoreAcc t.regs.r15.toBitVec t.regs.r14.toBitVec x.img

theorem mkAppC_pre (x : Args) (t : MachineData) :
    mkAppC.pre x t = StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec x.img := rfl

/-- The key of the call: word 1 of the node `app f a`. -/
abbrev Args.k (x : Args) : BitVec 64 := pack x.f x.a
/-- The slot the probe is at after `d` steps. -/
abbrev Args.slotAt (x : Args) (d : Nat) : Nat := x.img.tapp.walk (x.img.tapp.home x.k) d

inductive Cut | entry | probe (d : Nat)

/-- What holds at the probe head after `d` probes: every earlier probe met an occupied slot holding another key. -/
def ProbeRegs (x : Args) (t : MachineData) (d : Nat) (s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
  s.regs.rdi.toBitVec.toNat = x.f ∧ s.regs.rsi.toBitVec.toNat = x.a ∧
  s.regs.rdx.toBitVec = x.k ∧ s.regs.r8.toBitVec = x.img.tapp.base ∧
  s.regs.rax.toBitVec.toNat = 4 * x.slotAt d ∧ d < x.img.tapp.n ∧
  ∀ e, e < d → x.img.tapp.slot (x.slotAt e) ≠ 0 ∧ x.img.ws.getD (x.img.tapp.slot (x.slotAt e) + 1) 0 ≠ x.k

/-- The access facts at a cut: the store's bytes at the registers `r15`/`r14`, the return cell. -/
def CutAcc (x : Args) (s : MachineData) : Prop :=
  StoreAcc s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∧ RdOK s.regs.rsp.toBitVec 8

def cuts (x : Args) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts Cut where
  lab | .entry => "st_mk_app" | .probe _ => "st_mk_app__probe"
  pre
    | .entry => fun s => s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧
        mkAppC.args x s ∧ mkAppC.acc x s ∧ RdOK s.regs.rsp.toBitVec 8
    | .probe d => fun s => ProbeRegs x t d s ∧ CutAcc x s
  mem
    | .entry => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗ (mkAppC.pre x t.noMem ∗ R))
    | .probe _ => fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
        memRegion (s.regs.rsp.toBitVec - BitVec.ofNat 64 0) 0 ∗
        (StoreCells s.regs.r15.toBitVec s.regs.r14.toBitVec x.img ∗ R))
  meas
    | .entry => fun _ => 2 ^ 64
    | .probe d => fun _ => x.img.tapp.n - d

/-! ## Word indices and values in the forms the stepper leaves -/

theorem idx_off (b y z : BitVec 64) : b + y + z - b = y + z := by
  rw [BitVec.add_assoc, BitVec.add_comm b, BitVec.add_sub_cancel]

theorem idx_top0 {n : Nat} (h : n < 2 ^ 60) : (BitVec.ofNat 64 n * 8#64).toNat / 8 = n := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem idx_top8 {n : Nat} (h : n < 2 ^ 60) : (BitVec.ofNat 64 n * 8#64 + 8#64).toNat / 8 = n + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem idx_top16 {n : Nat} (h : n < 2 ^ 60) : (BitVec.ofNat 64 n * 8#64 + 16#64).toNat / 8 = n + 2 := by
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

theorem setWidth32_ofNat {n : Nat} (h : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega

/-- The machine writes the header, then words 1 and 2; `missImg` lists them the other way. -/
theorem set3_comm (ws : List (BitVec 64)) (i : Nat) (w k z : BitVec 64) :
    ((ws.set i w).set (i + 1) k).set (i + 2) z = ((ws.set (i + 1) k).set (i + 2) z).set i w := by
  rw [List.set_comm w k (by omega : i ≠ i + 1), List.set_comm w z (by omega : i ≠ i + 2)]

theorem slot_ne_of_beq {vs : List (BitVec 32)} {i : Nat} (h : (vs.getD i 0#32 == 0#32) = false) :
    (vs.getD i 0#32).toNat ≠ 0 := by
  intro h0
  have h0' : vs.getD i 0#32 = 0#32 := BitVec.eq_of_toNat_eq (by simpa using h0)
  rw [h0'] at h; exact absurd h (by decide)

theorem put_base (t : HotImg) (i h : Nat) : (t.put i h).base = t.base := rfl
theorem put_lg (t : HotImg) (i h : Nat) : (t.put i h).lg = t.lg := rfl
theorem put_count (t : HotImg) (i h : Nat) : (t.put i h).count = t.count + 1 := rfl
theorem put_limit (t : HotImg) (i h : Nat) : (t.put i h).limit = t.limit := rfl
theorem put_slots (t : HotImg) (i h : Nat) : (t.put i h).slots = t.slots.set i (BitVec.ofNat 32 h) := rfl

/-- An end at `cl_exhausted`: the contract's end, the caller's frame unchanged. -/
theorem mk_exh {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} {A C : SepProp}
    (hsp : st.regs.rsp = t.regs.rsp) (h14 : st.regs.r14 = t.regs.r14) (h15 : st.regs.r15 = t.regs.r15)
    (hdf : st.df = false) (hkept : Kept t st) (hm : st.dmem ⊨ A ∗ (C ∗ R)) :
    mkAppC.Outcome 0 x R ra t ⟨st, Kraken.Labels.label! "cl_exhausted"⟩ := by
  refine Or.inr ⟨⟨rfl, hsp, h14, h15, hdf, hkept⟩, ?_⟩
  rw [← SepProp.sepConj_assoc] at hm
  exact SepProp.Satisfies.mono (SepProp.sepConj_mono_left (SepProp.entails_anyHeap _)) hm

/-- A return of `st_mk_app`: what the contract's outcome asks, from the result and the memory. -/
theorem mk_ret {x : Args} {R : SepProp} {ra : Int64} {t st : MachineData} (st' : Store) (img' : StoreImg)
    (hrsp : st.regs.rsp.toBitVec = t.regs.rsp.toBitVec + 8#64) (hdf : st.df = false)
    (hsaved : Kraken.X64.SysV.SavedRegs t st) (hkept : Kept t st)
    (hres : x.st.mkApp x.f x.a = some (st.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK st' img' ∧ Grow x.img img' ∧
      Fresh0 x.img img' st.regs.rax.toBitVec.toNat 2)
    (hm : st.dmem ⊨ (t.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗
      (StoreCells t.regs.r15.toBitVec t.regs.r14.toBitVec img' ∗ R)) :
    mkAppC.Outcome 0 x R ra t ⟨st, ra⟩ := by
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, hsaved, ?_⟩, hkept, trivial⟩
  apply sysv_ret_mem (by omega)
  simp only [mkAppC, BitVec.sub_zero, memRegion_zero, SepProp.emp_sepConj]
  refine SepProp.Satisfies.mono
    (SepProp.sepConj_mono (pointsTo64_memRegion _ _) (SepProp.sepConj_mono_left ?_)) hm
  exact Entails.sepExists_right st' (Entails.sepExists_right img' (SepProp.pure_intro hres))

/-- A decodable child lies inside the arena and below `2^32`. -/
theorem kid_facts {st : Store} {img : StoreImg} (hok : StoreImgOK st img) {h : Nat}
    (hd : (st.decodeE h).isSome) : h < img.ws.length ∧ h < 2 ^ 32 := by
  obtain ⟨v, hv⟩ := live_of_decodeE hd
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 : h < st.top := lt_top_of_nodes hok.wf hent
  have h2 := hok.wf.top_le
  have h3 := hok.wf.cap_le
  have h4 := hok.arena.len
  omega

/-- An occupied T_APP slot names a node whose words 0 and 1 lie inside the arena. -/
theorem slot_facts {st : Store} {img : StoreImg} (hok : StoreImgOK st img) :
    ∀ i, i < img.tapp.n → img.tapp.slot i ≠ 0 → img.tapp.slot i + 2 ≤ img.ws.length := by
  intro i hi hs
  obtain ⟨v, hv, -⟩ := hok.tapp.sound i hi hs
  obtain ⟨ent, hent, -⟩ := node?_eq_some hv
  have h1 : 1 ≤ img.tapp.slot i ∧ img.tapp.slot i + ent.node.words ≤ st.top := hok.wf.span _ ent hent
  have h2 := two_le_words ent.node
  have h3 := hok.wf.top_le
  have h4 := hok.arena.len
  omega

set_option maxHeartbeats 1000000 in
theorem r_entry {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) :
    (cuts x R ra t).Region (mkAppC.Outcome 0 x R ra t) .entry := by
  xenter hk
  obtain ⟨hsp, hsaved, hdf, hkept, ⟨hok, hfd, had, hdi, hsi⟩, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := (hacc : StoreAcc s.regs.r15.toBitVec s.regs.r14.toBitVec x.img)
  obtain ⟨hbx, hbp, h12, h13, h14, h15⟩ := hsaved
  rw [mkAppC_pre]
  simp only [StoreCells, HotCells]
  rw [← h14, ← h15]
  obtain ⟨-, hf32⟩ := kid_facts hok hfd
  obtain ⟨-, ha32⟩ := kid_facts hok had
  have hkey := key_regs hdi hsi hf32 ha32
  have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
  xrun hk
  xcut (.probe 0)
  · refine ⟨⟨hsp, ⟨hbx, hbp, h12, h13, h14, h15⟩, hdf, hkept, hdi, hsi, hkey, rfl, ?_, Nat.two_pow_pos _,
      fun e he => absurd he (Nat.not_lt_zero e)⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
    show ((11400714819323198485#64 * (s.regs.rsi.toBitVec <<< 32 ||| s.regs.rdi.toBitVec)) >>>
        ((BitVec.extractLsb' 0 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8
          (BitVec.ofNat 64 (62 - x.img.tapp.lg)))))).toNat &&& 63) &&& 18446744073709551612#64).toNat =
        4 * x.img.tapp.walk (x.img.tapp.home x.k) 0
    rw [shamt hok.tapp.lg_pos hok.tapp.lg_le, hkey, home_rax _ _ hok.tapp.lg_pos hok.tapp.lg_le]
    unfold HotImg.walk
    rw [Nat.add_zero, Nat.mod_eq_of_lt (HotImg.home_lt _ _ hok.tapp.lg_pos hok.tapp.lg_le)]
  · simp only [StoreCells, HotCells]
    xsep hm
  · show x.img.tapp.n - 0 < 2 ^ 64
    omega

set_option maxHeartbeats 4000000 in
theorem r_probe {k : Nat} (hk : XInfixAt code k) (x : Args) (R : SepProp) (ra : Int64)
    (t : MachineData) (d : Nat) (hok : StoreImgOK x.st x.img)
    (hfw : x.f < x.img.ws.length) (haw : x.a < x.img.ws.length) (hws : x.img.ws.length ≤ 2 ^ 32)
    (hsl : ∀ i, i < x.img.tapp.n → x.img.tapp.slot i ≠ 0 → x.img.tapp.slot i + 2 ≤ x.img.ws.length)
    (hfd : (x.st.decodeE x.f).isSome) (had : (x.st.decodeE x.a).isSome) :
    (cuts x R ra t).Region (mkAppC.Outcome 0 x R ra t) (.probe d) := by
  xenter hk
  obtain ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, hrax, hd, hprev⟩, hacc, hrS⟩ := hpre
  obtain ⟨hwS, hwB, hwA, hwL, hwP⟩ := hacc
  have hwT : WrOK s.regs.r8.toBitVec (4 * x.img.tapp.n) := by rw [hr8]; exact hwA
  simp only [StoreCells, HotCells]
  rw [← hr8]
  have hwl : x.slotAt d < x.img.tapp.n := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hlen : x.img.tapp.slots.length = x.img.tapp.n := hok.tapp.len
  have hdi' : s.regs.rdi.toBitVec.toNat < x.img.ws.length := by omega
  have hsi' : s.regs.rsi.toBitVec.toNat < x.img.ws.length := by omega
  xrun hk
  · rename_i hnz
    have h2 := hsl _ (show s.regs.rax.toBitVec.toNat / 4 < x.img.tapp.n by omega)
      (by
        simp only [HotImg.slot]; intro h0
        have h0' : x.img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 = 0#32 :=
          BitVec.eq_of_toNat_eq (by simpa using h0)
        rw [h0'] at hnz; exact absurd hnz (by decide))
    replace h2 : (x.img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32).toNat + 2 ≤
        x.img.ws.length := h2
    have h2' : (BitVec.setWidth 64 (x.img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32)).toNat + 2 ≤
        x.img.ws.length := by rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]; exact h2
    have hi : s.regs.rax.toBitVec.toNat / 4 = x.slotAt d := by omega
    have hnz' : x.img.tapp.slot (x.slotAt d) ≠ 0 := by
      have := slot_ne_of_beq hnz; rw [hi] at this; exact this
    xrun hk
    ·
      have hne : (x.img.ws.getD ((s.regs.r15.toBitVec + BitVec.setWidth 64
          (x.img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32) * 8#64 + 8#64 -
            s.regs.r15.toBitVec).toNat / 8) 0#64 == s.regs.rdx.toBitVec) = false := by assumption
      rw [idx_off, idx8_slot, hi, hdx] at hne
      have hne' : x.img.ws.getD (x.img.tapp.slot (x.slotAt d) + 1) 0 ≠ x.k := by
        intro h; rw [← h] at hne; simp [HotImg.slot] at hne
      have hd1 : d + 1 < x.img.tapp.n := by
        refine Nat.lt_of_not_le fun hc => ?_
        obtain ⟨de, hde, hz⟩ := hok.tapp.exists_empty (x.img.tapp.home x.k)
        rcases Nat.lt_or_ge de d with h | h
        · exact (hprev de h).1 hz
        · have : de = d := by omega
          subst this; exact hnz' hz
      xcut (.probe (d + 1))
      · refine ⟨⟨hsp, hsaved, hdf, hkept, hdi, hsi, hdx, hr8, ?_, hd1, ?_⟩, ⟨hwS, hwB, hwA, hwL, hwP⟩, hrS⟩
        · show ((s.regs.rax.toBitVec + 4#64) &&& BitVec.ofNat 64 ((x.img.tapp.n - 1) * 4)).toNat =
            4 * x.img.tapp.walk (x.img.tapp.home x.k) (d + 1)
          rw [wrap_toNat x.img.tapp hrax hwl hok.tapp.lg_le, HotImg.walk_succ]
        · intro e he
          rcases Nat.lt_or_ge e d with h | h
          · exact hprev e h
          · have : e = d := by omega
            subst this; exact ⟨hnz', hne'⟩
      · simp only [StoreCells, HotCells]
        rw [hr8] at hm
        xsep hm
      · show x.img.tapp.n - (d + 1) < x.img.tapp.n - d
        omega
    ·
      have heq : x.img.ws.getD ((s.regs.r15.toBitVec + BitVec.setWidth 64
          (x.img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32) * 8#64 + 8#64 -
            s.regs.r15.toBitVec).toNat / 8) 0#64 = s.regs.rdx.toBitVec := by assumption
      xend
      rw [idx_off, idx8_slot, hi, hdx] at heq
      have hf32 : x.f < 2 ^ 32 := by omega
      have ha32 : x.a < 2 ^ 32 := by omega
      have hv := hok.tapp.hit_app hok.wf hok.arena hwl hnz' hf32 ha32 heq
      refine mk_ret x.st x.img (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
        ⟨?_, hok, Grow.refl _, ?_⟩ ?_
      · rw [mkApp_hit hok.wf hv]
        simp only [hi, HotImg.slot]
        show some ((x.img.tapp.slots.getD (x.slotAt d) 0#32).toNat, x.st) =
          some ((BitVec.setWidth 64 (x.img.tapp.slots.getD (x.slotAt d) 0#32)).toNat, x.st)
        rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt
          (by have := (x.img.tapp.slots.getD (x.slotAt d) 0#32).isLt; omega)]
      ·
        apply Fresh0.of_lt
        obtain ⟨ent, hent, -⟩ := node?_eq_some hv
        have hlt : x.img.tapp.slot (x.slotAt d) < x.st.top := lt_top_of_nodes hok.wf hent
        have hv32 := (x.img.tapp.slots.getD (x.slotAt d) 0#32).isLt
        show (BitVec.setWidth 64 (x.img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32)).toNat < x.img.top
        rw [hi, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hok.top]
        exact hlt
      · show m ⊨ _
        simp only [StoreCells, HotCells]
        rw [hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
        xsep hm
  ·
    xend; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    xend; exact mk_exh hsp hsaved.2.2.2.2.1 hsaved.2.2.2.2.2 hdf hkept hm
  ·
    have hz : x.img.tapp.slots.getD (s.regs.rax.toBitVec.toNat / 4) 0#32 = 0#32 := by assumption
    have hcnt : (BitVec.ofNat 64 x.img.tapp.count).ult (BitVec.ofNat 64 x.img.tapp.limit) = true := by
      assumption
    have hroom : (BitVec.ofNat 64 x.img.limit).ult (BitVec.ofNat 64 x.img.top + 3#64) = false := by
      assumption
    have hlimw : x.img.limit = x.img.ws.length := hok.limit.trans hok.arena.len.symm
    have htop3 : x.img.top + 3 ≤ x.img.ws.length := by
      have hl := hok.wf.top_le
      have hc := hok.wf.cap_le
      have ht := hok.top
      have hli := hok.limit
      simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hroom
      omega
    xrun hk
    xend
    have hf32 : x.f < 2 ^ 32 := by omega
    have ha32 : x.a < 2 ^ 32 := by omega
    have hi : s.regs.rax.toBitVec.toNat / 4 = x.slotAt d := by omega
    rw [idx8 hdi hf32, idx8 hsi ha32, idx_top0 (by omega), idx_off, idx_off, idx_top8 (by omega),
      idx_top16 (by omega), hi, setWidth32_ofNat (by omega), ofNat_add_ofNat, ofNat_add_ofNat, hdx,
      set3_comm, hr8, hsp, hsaved.2.2.2.2.1, hsaved.2.2.2.2.2] at hm
    have hz' : x.img.tapp.slot (x.slotAt d) = 0 := by
      show (x.img.tapp.slots.getD (x.slotAt d) 0#32).toNat = 0
      rw [← hi, hz]; rfl
    have hmiss := hok.tapp.miss_app hok.wf hok.arena hd hz' (fun e he => (hprev e he).2)
    have hlim : x.img.tapp.count < x.img.tapp.limit := by
      have hl := hok.tapp.limit_lt
      have hcl := hok.tapp.limit
      have hpow : x.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hok.tapp.lg_le
      rw [ult_ofNat_iff (by omega) (by omega)] at hcnt
      simpa using hcnt
    have hroom' : x.st.top + 3 ≤ x.st.cap := by rw [← hok.top, ← hok.limit]; omega
    obtain ⟨st', hmk, hok'⟩ := hok.miss_app hfd had hmiss hroom' hd hz' (fun e he => (hprev e he).1) hlim
      (hdrApp_ok hok.wf hok.arena hfd had)
    refine mk_ret st' _ (by show s.regs.rsp.toBitVec + 8#64 = _; rw [hsp]) hdf hsaved hkept
      ⟨?_, hok', Grow.miss _ _ _ _ _, ?_⟩ ?_
    · rw [hmk]
      show some (x.st.top, st') =
        some ((BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.img.top))).toNat, st')
      rw [setWidth32_ofNat (by omega), BitVec.toNat_setWidth, BitVec.toNat_ofNat, hok.top]
      congr 2
      have := hok.wf.top_le; have := hok.wf.cap_le
      omega
    ·
      have htopv : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.img.top))).toNat = x.img.top := by
        rw [setWidth32_ofNat (by omega), BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      show Fresh0 _ _ (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 x.img.top))).toNat 2
      rw [htopv]
      exact Fresh0.missImg htop3 _ _ _ _
    · show m ⊨ _
      simp only [StoreCells, HotCells, missImg, HotImg.put_n, put_base, put_lg, put_count, put_limit,
        put_slots, hdrApp, BitVec.ofNat_eq_ofNat]
      simp only [Args.k] at hm
      xsep hm

/-- **`st_mk_app` meets its contract** on every host that holds its code, at every placement `k`: the
composition of the two regions. -/
theorem mkApp_meets_code {k : Nat} (hk : XInfixAt code k) :
    mkAppC.Meets 0 (Kraken.Labels.label! "st_mk_app") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by omega) hcall
  obtain ⟨_, hdf, _⟩ := hcall
  obtain ⟨hok, hfd, had, hdi, hsi⟩ := hargs
  obtain ⟨hfw, -⟩ := kid_facts hok hfd
  obtain ⟨haw, -⟩ := kid_facts hok had
  have hws : x.img.ws.length ≤ 2 ^ 32 := hok.arena.len ▸ hok.wf.cap_le
  exact (cuts x R ra t).runs_label
    (fun | .entry => r_entry hk x R ra t
         | .probe d => r_probe hk x R ra t d hok hfw haw hws (slot_facts hok) hfd had)
    .entry rfl ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, ⟨hok, hfd, had, hdi, hsi⟩, hacc,
      hstk.ret (by decide)⟩ hmem

omit [XHost] in
theorem code_eq_text : code = ConLecheX86.Text.InstRev3.fn.st_mk_app := by rfl

/-- **`st_mk_app` meets its contract.** The code the reader reads from the pinned text of `st_mk_app`, placed
anywhere in any host program, meets `mkAppC`: for every store image that stands for an M1 store (`StoreImgOK`) and
every two decodable children `f`, `a`, the call returns with the System V registers kept and `rax` = the handle `h`
with `Store.mkApp f a = some (h, st')`, the image of `st'` in memory (`StoreImgOK st' img'`, old words kept:
`Grow`, a new node's cache word 0: `Fresh0`), nothing outside the arena, T_APP and the state words changed; or it
ends at `cl_exhausted` (T_APP at its load limit, or no room in the arena) with the caller's frame unchanged. -/
theorem st_mk_app_meets {k : Nat} (hk : XInfixAt ConLecheX86.Text.InstRev3.fn.st_mk_app k) :
    mkAppC.Meets 0 (Kraken.Labels.label! "st_mk_app") :=
  mkApp_meets_code (code_eq_text ▸ hk)

end ConLecheX86.Prove.Store.MkApp
