import ConLecheX86.F2.Prove.Kept.PairFarLook
import ConLecheX86.F2.Prove.Kept.WcorePutProbe
import ConLecheX86.Prove.Kept.Tail

open Kraken.X64

open Kraken.X64.Parser
open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLecheX86.Prove.Kept.Keep ConLecheX86.Prove.Exit

namespace ConLecheX86.F2.Prove.Kept.PairFar

open ConLecheX86.F2.Prove.Kept.PairHome

variable [XHost]

inductive ICut | go

/-- What holds at the head. -/
def IRegs (x : InArgs) (t s : MachineData) : Prop :=
  s.regs.rsp = t.regs.rsp ∧ Kraken.X64.SysV.SavedRegs t s ∧ s.df = false ∧ Kept t s ∧ s.regs.rdx = t.regs.rdx ∧ s.regs.rsi = t.regs.rsi ∧ s.regs.rdi = t.regs.rdi ∧
  s.regs.r8 = t.regs.r8 ∧ s.regs.r10 = t.regs.r10

def icuts (x : InArgs) (R : SepProp) (ra : Int64) (t : MachineData) : Cuts ICut where
  lab _ := "pm_in"
  pre _ := fun s => IRegs x t s
  mem _ := fun s => SepProp.Satisfies ((s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ memRegion (s.regs.rsp.toBitVec - 32#64) 32 ∗ (HCells s.regs.r14.toBitVec x.h ∗ R))
  meas _ := fun _ => 0

omit [XHost] in
theorem getD_same {l : List (BitVec 64)} {i : Nat} (v : BitVec 64) (h : i < l.length) : (l.set i v).getD i 0#64 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, ite_eq_left rfl, ite_eq_left h]; rfl

omit [XHost] in
/-- The three stores at a place are one entry written. -/
theorem put_cells {h : HImg} {k : Key} {d : Nat} {r : Bool} {A K D N : BitVec 64} (hA : A = h.base + BitVec.ofNat 64 (16 * way hLg k d)) (hwl : 2 * way hLg k d + 1 < h.ws.length)
    (hK : K = keyW k.1.1 k.1.2) (hD : D.toNat % 2 ^ 32 = lowW k r) (hN : N = BitVec.ofNat 64 h.num) (hn : h.num < 2 ^ 32) (room : Nat) :
    ((h.ws.set ((A - h.base).toNat / 8) K).set ((A + 8#64 - h.base).toNat / 8)
      (putW ((h.ws.set ((A - h.base).toNat / 8) K).getD ((A + 8#64 - h.base).toNat / 8) 0#64) ((A + 8#64 - h.base).toNat % 8) Width.W32 (BitVec.setWidth 32 D))).set
      ((A + 12#64 - h.base).toNat / 8)
      (putW (((h.ws.set ((A - h.base).toNat / 8) K).set ((A + 8#64 - h.base).toNat / 8)
        (putW ((h.ws.set ((A - h.base).toNat / 8) K).getD ((A + 8#64 - h.base).toNat / 8) 0#64) ((A + 8#64 - h.base).toNat % 8) Width.W32 (BitVec.setWidth 32 D))).getD
        ((A + 12#64 - h.base).toNat / 8) 0#64) ((A + 12#64 - h.base).toNat % 8) Width.W32 (BitVec.setWidth 32 N)) = (h.write k d r room).ws := by
  rw [off_at0 hA, off_at (o := 8) hA (by decide), off_at (o := 12) hA (by decide), show 16 * way hLg k d / 8 = 2 * way hLg k d by lia,
    show (16 * way hLg k d + 8) / 8 = 2 * way hLg k d + 1 by lia, show (16 * way hLg k d + 12) / 8 = 2 * way hLg k d + 1 by lia,
    show (16 * way hLg k d + 8) % 8 = 0 by lia, show (16 * way hLg k d + 12) % 8 = 4 by lia]
  show _ = (h.ws.set (2 * way hLg k d) (keyW k.1.1 k.1.2)).set (2 * way hLg k d + 1) (valW r k.2 h.num)
  generalize 2 * way hLg k d = i at hwl ⊢
  rw [hK, List.set_set, getD_same _ (by rw [List.length_set]; exact hwl)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hr := r.toNat_le
  rw [WcorePut.putW_hi32_toNat, WcorePut.putW_lo32_toNat, BitVec.toNat_setWidth, hD, hN, num32 hn]
  unfold valW lowW
  rw [BitVec.toNat_ofNat]
  have : (r.toNat + 2 ^ 8 * k.2) < 2 ^ 32 := by rw [show r.toNat + 2 ^ 8 * k.2 = lowW k r from rfl, ← hD]; exact Nat.mod_lt _ (by decide)
  lia

/-- The return of `pm_in`, said by the state `s` at the head. -/
theorem in_ret {x : InArgs} {R : SepProp} {ra : Int64} {t s st : MachineData} {h' : HImg} (hr : IRegs x t s)
    (hrsp : st.regs.rsp.toBitVec = s.regs.rsp.toBitVec + 8#64) (hdf : st.df = false) (hsaved : Kraken.X64.SysV.SavedRegs s st) (hkept : Kept s st)
    (h2 : st.regs.rdx = s.regs.rdx) (h3 : st.regs.rsi = s.regs.rsi) (h4 : st.regs.rdi = s.regs.rdi) (h5 : st.regs.r8 = s.regs.r8) (h6 : st.regs.r10 = s.regs.r10)
    (hpost : InPost x.h x.m x.k x.r h') (h9 : st.regs.r9.toBitVec = BitVec.ofNat 64 h'.num)
    (hm : st.dmem ⊨ (s.regs.rsp.toBitVec ↦₆₄ ra.toBitVec) ∗ (memRegion (s.regs.rsp.toBitVec - 32#64) 16 ∗ memRegion (s.regs.rsp.toBitVec - 16#64) 8 ∗ memRegion (s.regs.rsp.toBitVec - 8#64) 8) ∗
      (HCells s.regs.r14.toBitVec h' ∗ R)) : inC.Outcome 32 x R ra t ⟨st, ra⟩ := by
  obtain ⟨hsp, ⟨a1, a2, a3, a4, a5, a6⟩, -, ⟨k1, k2, k3, k4⟩, hdx, hsi, hdi, h8, h10⟩ := hr
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hsaved
  obtain ⟨j1, j2, j3, j4⟩ := hkept
  rw [hsp] at hrsp hm
  rw [a5] at hm
  refine Or.inl ⟨rfl, ⟨hrsp, hdf, ⟨g1.trans a1, g2.trans a2, g3.trans a3, g4.trans a4, g5.trans a5, g6.trans a6⟩, ?_⟩, ⟨j1.trans k1, j2.trans k2, j3.trans k3, j4.trans k4⟩,
    ⟨h2.trans hdx, h3.trans hsi, h4.trans hdi, h5.trans h8, h6.trans h10⟩⟩
  apply sysv_ret_mem (by lia)
  rw [show BitVec.ofNat 64 32 = 32#64 from rfl, room32w]
  refine SepProp.Satisfies.mono (sepConj_mono (pointsTo64_memRegion _ _) (sepConj_mono_right (sepConj_mono_left ?_))) hm
  simp only [inC, MachineData.noMem]
  refine entails_trans ?_ (SepProp.sepExists_intro h')
  exact SepProp.pure_intro ⟨hpost, h9⟩

set_option maxHeartbeats 4000000 in
theorem i_go {k : Nat} (hk : XInfixAt codeI k) (hway : wayC.Meets 16 (Kraken.Labels.label! "pm_way")) (x : InArgs) (R : SepProp) (ra : Int64) (t : MachineData)
    (hal : Kraken.X64.Stack.EntryAligned t) (hargs : inC.args x t) (hacc : inC.acc x t) (hstk : StackOK 32 t) :
    (icuts x R ra t).Region (inC.Outcome 32 x R ra t) .go := by
  xenter hk
  obtain ⟨h, mp, k0, r0⟩ := x
  obtain ⟨hrel, hkey, hr8, hdxw, hroom⟩ := id hargs
  simp only [] at hrel hkey hr8 hdxw hroom
  obtain ⟨hS, hM⟩ := id hacc
  obtain ⟨hsp, hsaved, hdf, hk0, hdx, hsi, hdi, h8, h10⟩ := hpre
  obtain ⟨hsr, hsw⟩ := id hstk
  unfold Kraken.X64.Stack.EntryAligned at hal
  rw [← hsp] at hal hsr hsw
  rw [← h8] at hr8
  rw [← hdx] at hdxw
  have h14 : s.regs.r14 = t.regs.r14 := hsaved.2.2.2.2.1
  rw [← h14] at hS
  have hM' : WrOK h.base (8 * h.ws.length) := hM
  have hnum : (⟨BitVec.setWidth 64 (BitVec.ofNat 32 h.num)⟩ : UInt64).toBitVec = BitVec.ofNat 64 h.num := by
    show BitVec.setWidth 64 (BitVec.ofNat 32 h.num) = _
    apply BitVec.eq_of_toNat_eq
    have := hrel.num_lt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia
  simp only [HCells]
  rw [room32w]
  xrun hk
  xcallHe hway with (⟨h, mp, k0⟩ : WayArgs) (frame := F)
  case hd => decide
  case hmem =>
    simp only [wayC, HCells, callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    rw [show s.regs.rsp.toBitVec - 8#64 - 8 = s.regs.rsp.toBitVec - 16#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia), show s.regs.rsp.toBitVec - 16#64 - BitVec.ofNat 64 16 = s.regs.rsp.toBitVec - 32#64 by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)]
    xent
  case hal => show (s.regs.rsp.toBitVec - 8#64).toNat % 16 = 0; ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
  case hdf => exact hdf
  case hacc => exact ⟨hS, hM'⟩
  case hstk =>
    show StackAt 16 (s.regs.rsp.toBitVec - 8#64 - 8)
    exact ⟨hsr.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)), hsw.within (by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia))⟩
  case hargs =>
    refine ⟨hrel, hkey, hr8, hnum, ?_⟩
    show (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rdx.toBitVec >>> 8)).toNat % 2 ^ 8 = k0.2
    have := r0.toNat_le
    have h256 := hkey.2.2
    unfold lowW at hdxw
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, hdxw, Nat.shiftRight_eq_div_pow]
    lia
  case hend => intro _ _ _ hends _; exact hends.elim
  case hret =>
    intro s1 hres
    obtain ⟨⟨d, hend, hax⟩, e1, e2, e3, e4, e5, e6, e7⟩ := hres
    simp only [callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64] at hax e1 e2 e3 e4 e5 e6 e7
    simp only [wayC, HCells, callEntry, afterCall, MachineData.noMem, Reg64s.get64, Reg64s.set64]
    have hwl := hrel.way_lt k0 d
    have hwr := hrel.wrap
    have hT : RdOK h.base (8 * h.ws.length) := RdOK.of_wr hM'
    have hA' := at_nat hrel hax
    xrun hk
    ·
      have h1 := congrArg BitVec.toNat (show BitVec.setWidth 32 _ = _ by assumption)
      rw [num_at hax, e6, hnum, num32 hrel.num_lt] at h1
      obtain ⟨h2, h3⟩ := hend.2 h1
      xend
      refine in_ret (x := ⟨h, mp, k0, r0⟩) (h' := h.write k0 d r0 h.room) ⟨hsp, hsaved, hdf, hk0, hdx, hsi, hdi, h8, h10⟩ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ e2 e3 e4 e5 e7
        ⟨hrel.over hend.1 h1 h2 h3 ⟨hkey.1, hkey.2.1⟩ hkey.2.2 r0, rfl, rfl⟩ (e6 ▸ hnum) ?_
      · rw [put_cells hax hwl (e5 ▸ hr8) (e2 ▸ hdxw) (e6 ▸ hnum) hrel.num_lt h.room] at hm
        simp only [HCells, HImg.write] at hm ⊢
        xsep hm
    ·
      have h1 := ne_of_beq (show (BitVec.setWidth 32 _ == _) = false by assumption)
      rw [num_at hax, e6, hnum, num32 hrel.num_lt] at h1
      have hr32 : h.room < 2 ^ 32 := by have := hrel.room; unfold hBound at this; lia
      have hr0 : 0 < h.room := hroom
      xend
      refine in_ret (x := ⟨h, mp, k0, r0⟩) (h' := h.write k0 d r0 (h.room - 1)) ⟨hsp, hsaved, hdf, hk0, hdx, hsi, hdi, h8, h10⟩ rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ e2 e3 e4 e5 e7
        ⟨hrel.new hend.1 h1 hr0 ⟨hkey.1, hkey.2.1⟩ hkey.2.2 r0, rfl, rfl⟩ (e6 ▸ hnum) ?_
      · rw [put_cells hax hwl (e5 ▸ hr8) (e2 ▸ hdxw) (e6 ▸ hnum) hrel.num_lt (h.room - 1), show BitVec.ofNat 32 h.room - 1#32 = BitVec.ofNat 32 (h.room - 1) by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; lia] at hm
        simp only [HCells, HImg.write] at hm ⊢
        xsep hm

/-- **`pm_in` meets its contract.** -/
theorem pm_in_code {k : Nat} (hk : XInfixAt codeI k) (hway : wayC.Meets 16 (Kraken.Labels.label! "pm_way")) : inC.Meets 32 (Kraken.Labels.label! "pm_in") := by
  intro x R ra t hcall hargs hacc hstk
  have hmem := sysv_call_heap (by lia) hcall
  obtain ⟨hal, hdf, _⟩ := hcall
  exact (icuts x R ra t).runs_label (fun | .go => i_go hk hway x R ra t hal hargs hacc hstk) .go rfl
    ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hdf, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ hmem

end ConLecheX86.F2.Prove.Kept.PairFar
