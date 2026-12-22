import ConLecheX86.F2.Prove.Walk.GoPBase
import ConLecheX86.F2.Store.WordsAt2
import ConLecheX86.F2.Prove.Store.MkApp2Kids
import ConLecheX86.Prove.Kept.Tail
import ConLecheX86.Hand.Prove.Walk.LbrApp

open X86WP X86WP.Heap X86WP.Mech X86WP.Loop SepProp
open ConLeche ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Link ConLecheX86.Prove.Store
open ConLecheX86.F2.Prove.Walk
open ConLecheX86.Prove.Walk.GoP

namespace ConLecheX86.F2.Prove.Walk.GoP

/-- `shlq $32, %rax; leaq (%rax,%rbx), %r9` is the key `pack f a`: the shifted second result has zero low bits. -/
theorem key_lea {x y : BitVec 64} {f a : Nat} (hx : x.toNat = f) (hy : y.toNat = a) (hf : f < 2 ^ 32)
    (ha : a < 2 ^ 32) : y <<< 32 + x = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, hx, hy, pack_toNat hf ha, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : a * 2 ^ 32 < 2 ^ 64)]
  omega
open_if_ns ConLecheX86.Prove ConLecheX86.Prove.Walk

open ConLecheX86.F2.Prove.Walk.GoCode

/-- The low byte of a unit, through the zero-extended register or read from memory, is the same byte. -/
theorem app_sw8 (u : BitVec 32) : (BitVec.setWidth 64 u).setWidth 8 = BitVec.setWidth 8 u := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have := u.isLt
  rw [Nat.mod_eq_of_lt (by omega : u.toNat < 2 ^ 64)]

/-- A view in an extension is the view in the store it extends. -/
theorem app_view_back {st st' : Store} (hx : Ext st st') {h : Handle} {v v' : NodeE} (hv : st.viewE? h = some v)
    (hv' : st'.viewE? h = some v') : st.viewE? h = some v' := by
  rw [hx.viewE? hv] at hv'
  obtain rfl := Option.some.inj hv'
  exact hv

/-- **The 64-bit read at unit `j` of two units `f`, `a`** (`cmpq %r9, 4(%r15,%rax,4)` reads units `j`, `j + 1` as
one word, unit `j` in the low half) is the key `pack f a`. -/
theorem app_u64At_of_units {us : List (BitVec 32)} {j f a : Nat} (h1 : us.getD j 0 = BitVec.ofNat 32 f)
    (h2 : us.getD (j + 1) 0 = BitVec.ofNat 32 a) (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) : u64At us j = pack f a := by
  apply BitVec.eq_of_toNat_eq
  rw [pack_toNat hf ha]
  unfold u64At
  rw [BitVec.toNat_append_eq_mul_add, h1, h2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf,
    Nat.mod_eq_of_lt ha]
  omega

/-- **The failed 8-byte compare of a probe**: the slot node's units h+1, h+2 read as one word differ from the key
`pack f a`, so the node is not `app f a`. -/
theorem app_notApp_of_u64 {us : List (BitVec 32)} {h f a : Nat} {r : BitVec 64} (hr : r = pack f a)
    (hf : f < 2 ^ 32) (ha : a < 2 ^ 32) (hne : (u64At us (h + 1) == r) = false) :
    ConLecheX86.F2.Prove.Store.MkApp.NotApp us h f a := by
  rintro ⟨h1, h2⟩
  rw [app_u64At_of_units h1 h2 hf ha, hr] at hne
  simp at hne

/-- The pushed word and the room below it are the entry's room, beside the return cell. -/
theorem app_fold2 {r : BitVec 64} {dd : Nat} (h8 : 8 ≤ dd) (hdd : dd < 2 ^ 64) (c q : BitVec 64) (P : SepProp)
    {m : Mem 64}
    (hm : m ⊨ (r ↦₆₄ c) ∗ memRegion (r - BitVec.ofNat 64 (dd - 8)) (dd - 8) ∗ ((r + 8#64) ↦₆₄ q) ∗ P) :
    m ⊨ ((r + 8#64) ↦₆₄ q) ∗ memRegion (r + 8#64 - BitVec.ofNat 64 dd) dd ∗ P := by
  have h1 : m ⊨ ((r ↦₆₄ c) ∗ memRegion (r - BitVec.ofNat 64 (dd - 8)) (dd - 8)) ∗ (((r + 8#64) ↦₆₄ q) ∗ P) :=
    Satisfies.mono (Entails.of_eq) hm
  have h2 := Satisfies.mono (sepConj_mono_left (re_fold h8 hdd c)) h1
  exact Satisfies.mono (Entails.of_eq) h2

/-- The slot of the argument `j` below the top of the argument stack (`movl -4(%r8,%rcx,4)` with `rcx = -j`):
`n - 1 - j` from the stack's base. -/
theorem app_off_neg (top J : BitVec 64) {n j : Nat} (hJ : J.toNat = j) (hj : j < n) (ht : 4 * n ≤ top.toNat) :
    (top + -J * 4#64 - 4#64 - (top - BitVec.ofNat 64 (4 * n))).toNat / 4 = n - 1 - j := by
  have hn := top.isLt
  have hA : (J * 4#64).toNat = 4 * j := by
    rw [BitVec.toNat_mul, hJ, BitVec.toNat_ofNat]; omega
  have e : top + -J * 4#64 - 4#64 - (top - BitVec.ofNat 64 (4 * n)) = BitVec.ofNat 64 (4 * (n - 1 - j)) := by
    rw [BitVec.neg_mul]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg, hA, BitVec.toNat_ofNat]
    omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- `negq` set the zero flag: the negated index was zero. -/
theorem app_neg_zero {J : Nat} (hJ : J < 2 ^ 64) (h : -(BitVec.ofNat 64 J) = 0#64) : J = 0 := by
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hJ] at h1
  omega

variable [XHost]

/-- A child's tag byte read from memory (`cmpb $1, 0(%r15,%rdi,4); je`) equal to 1: the child is a bound variable. -/
theorem app_tag_bvar {st : Store} {us : List (BitVec 32)} {j : Nat} {v : NodeE}
    (hv : st.viewE? j = some v) (ht : Store.fld (hdrAt us j) 0 8 = tagOf (.e v))
    (h : BitVec.setWidth 8 (us.getD j 0#32) = BitVec.ofNat 8 1) : ∃ i, st.viewE? j = some (.bvar i) :=
  (view_tag hv).1 (tag_of_eq (by decide) ht ((app_sw8 _).trans h))

set_option maxHeartbeats 4000000 in
theorem r_app_f {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a : Nat) (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.app_fw f a y) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hbx, hge, hv, hy, hrun1, hax32⟩ := hpre
  dsimp only [goMC] at hargs hacc
  have hxok := XOK.of_args (memo := false) (dd := dd) hargs
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  have hdd' := hrsp hge
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have hf32 := handle_lt32 hok.wf hdf'
  have ha32 := handle_lt32 hok.wf hda'
  have hdecy := decodeE_ext hy.ext hdec
  have hday := decodeE_ext hy.ext hda'
  obtain ⟨v, hvy, -, hfl, hwd, -, -⟩ := node_at hy.ok hdecy
  rw [hy.ext.viewE? hv] at hvy
  cases hvy
  simp only [Handle] at hwd
  obtain ⟨-, -, -, ef', hef'⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hdf' hrun1
  obtain ⟨va, hvay, htaga, -, hwa, -, -⟩ := node_at hy.ok hday
  obtain ⟨vax, hvax, -, -, -, -, -⟩ := node_at hok hda'
  have hsay := StoreAcc2.of_grow hsa hy.grow
  have hsax := hsa
  rw [← h14, ← h15] at hsay hsax
  have hy0 := hy
  rw [← h14] at hy
  have hS := hsay.state
  have hB := hsay.arena
  have hhi : (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat = a := by
    rw [hbx]; exact kid_val hfl.2 ha32
  have hrp : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hrbx : (BitVec.setWidth 64 (BitVec.setWidth 32 s.regs.rax.toBitVec)).toNat =
      s.regs.rax.toBitVec.toNat := by
    simp only [BitVec.toNat_setWidth]; omega
  have hsp' : s.regs.rsp.toBitVec.toNat + 8 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; bv_omega
  have hu3 : (Node.e (NodeE.app f a)).units = 3 := rfl
  have hw3 : s.regs.rbx.toBitVec.toNat + 2 < y.img.us.length := by rw [hbx]; omega
  have hua := Node.units_pos (Node.e va)
  have haw : (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < y.img.us.length := by
    rw [hhi]; omega
  have hws : y.img.us.length ≤ 2 ^ 32 := hy.ok.arena.len ▸ hy.ok.wf2.cap_le
  have hdeca : y.st.decodeE (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat =
      some ea := by rw [hhi]; exact hday
  simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  xrun hk
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
        (y.img.us.getD (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16)) =
        true := by
      assumption
    have hc := nocut_of_jbe hy.ok hdeca (by rw [hrp]; exact hbpL) rfl hj
    rw [hhi, hrp] at hc
    have ht1 : BitVec.setWidth 8 (y.img.us.getD (BitVec.setWidth 64
        (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32) = 1#8 := by
      assumption
    rw [hhi] at ht1
    obtain ⟨i, hvi⟩ := app_tag_bvar hvay htaga ht1
    have hvx := app_view_back hy.ext hvax hvi
    have hcx : lbrCut x.st a t.regs.rbp.toBitVec.toNat = false := by
      rw [← ConLecheX86.F2.Prove.Walk.lbrCut_ext hy.ext hda']; exact hc
    xcut (.app_av f a s.regs.rax.toBitVec.toNat y)
    · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hrbx, hge, hv, hy0, hrun1, hax32, by rw [hef']; rfl,
        hhi, hcx, i, hvx⟩
    · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm
  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
        (y.img.us.getD (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16)) =
        true := by
      assumption
    have hc := nocut_of_jbe hy.ok hdeca (by rw [hrp]; exact hbpL) rfl hj
    have hr32 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by bv_omega
    xcallRe ((ih (dd - 16) (by omega)).2) with (child x y ea)
    case frame =>
      exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [goMC_pre, child, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, callEntry,
        MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy ?_ ?_ ?_ ?_ ?_
      · show (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat < 2 ^ 32
        rw [hhi]; exact ha32
      · exact hdeca
      · show s.regs.rbp.toBitVec.toNat < satLbr
        rw [hrp]; exact hbpL
      · exact hc
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 16 + x.lim.toNat
        rw [hr32]; omega
    case hacc => exact child_acc hy hsax hwT hrA
    case hstk =>
      show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by rw [hsp]; bv_omega]
      exact StackAt.down hstk hdd (by omega)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb hm'))))
    case hret =>
      intro s' _
      rw [goMC_post]
      refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hφ
      rw [hhi, hrp] at hφ
      rw [hhi, hrp] at hc
      obtain ⟨hy1, hrun2, hr32', -, hxy⟩ := child_post hkn hy (c := a) hday hbpL hc hφ
      xrun hk
      xcut (.app_a f a s.regs.rax.toBitVec.toNat ⟨st', img', vi', gen', ws', c'⟩)
      · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hrbx, hge, hv,
          by rw [← h14]; exact hy1, ⟨y.st, hrun1, hrun2⟩, hax32, hr32', by rw [decodeE_ext hxy hef']; rfl⟩
      · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, child, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
        xsep hm

  ·
    have hj : (BitVec.setWidth 16 s.regs.rbp.toBitVec).ult (BitVec.setWidth 16
        (y.img.us.getD (BitVec.setWidth 64 (y.img.us.getD (s.regs.rbx.toBitVec.toNat + 2) 0#32)).toNat 0#32 >>> 16)) =
        false := by
      assumption
    have hc := cut_of_jbe hy.ok hdeca (by rw [hrp]; exact hbpL) rfl hj
    rw [hhi, hrp] at hc
    xcut (.app_a f a s.regs.rax.toBitVec.toNat y)
    · refine ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hrbx, hge, hv, hy0,
        ⟨y.st, hrun1, ?_⟩, hax32, ?_, by rw [hef']; rfl⟩
      · have e : ∀ r : Nat, r = a → Run x a (dep t) y.st y.st r := fun r hr => by subst hr; exact child_cut hc
        apply e
        have h1 := hhi
        simp only [BitVec.toNat_setWidth] at h1 ⊢
        omega
      · have h1 := hhi
        simp only [BitVec.toNat_setWidth] at h1 ⊢
        omega
    · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
      xsep hm

set_option maxHeartbeats 4000000 in
theorem r_app_av {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat}
    (ih : GoBelow V dm dd) (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a f' : Nat)
    (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.app_av f a f' y) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hbx, hge, hv, hy, hrun1, hf32', hdf'', hdiE, hcE, jb, hvb⟩ :=
    hpre
  dsimp only [goMC, MachineData.noMem] at hargs hacc
  have hxok := XOK.of_args (memo := false) (dd := dd) hargs
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, hdi32, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  have hdd' := hrsp hge
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have ha32 := handle_lt32 hok.wf hda'
  obtain ⟨ef'', hef''⟩ := Option.isSome_iff_exists.1 hdf''
  obtain ⟨hjd, hj16⟩ := bvar_facts hok.wf hvb hcE hbpL
  have hjd' : t.regs.rbp.toBitVec.toNat ≤ jb := hjd
  have hday := decodeE_ext hy.ext hda'
  have hvby := hy.ext.viewE? hvb
  have hcEy : lbrCut y.st a t.regs.rbp.toBitVec.toNat = false :=
    (ConLecheX86.F2.Prove.Walk.lbrCut_ext hy.ext hda' _).trans hcE
  obtain ⟨v, hv', -, hfl, hwd, -, -⟩ := node_at hy.ok hday
  rw [hvby] at hv'
  cases hv'
  have hdiN : s.regs.rdi.toBitVec.toNat = a := hdiE
  have hbpN : s.regs.rbp.toBitVec.toNat = t.regs.rbp.toBitVec.toNat := by rw [hbp]
  have hbpL' : s.regs.rbp.toBitVec.toNat < satLbr := by rw [hbpN]; exact hbpL
  have hcS : lbrCut y.st a s.regs.rbp.toBitVec.toNat = false := by rw [hbpN]; exact hcEy
  have hcR : lbrCut y.st s.regs.rdi.toBitVec.toNat s.regs.rbp.toBitVec.toNat = false := by
    rw [hdiN]; exact hcS
  have hdeca : y.st.decodeE s.regs.rdi.toBitVec.toNat = some ea := by rw [hdiN]; exact hday
  have hW : u64At y.img.us (s.regs.rdi.toBitVec.toNat + 2) = BitVec.ofNat 64 jb := by
    rw [hdiN]; exact hfl
  have hWn : (u64At y.img.us (s.regs.rdi.toBitVec.toNat + 2)).toNat = jb := by
    rw [hW, BitVec.toNat_ofNat]; omega
  have hw1 : s.regs.rdi.toBitVec.toNat + 2 + 1 < y.img.us.length := by
    have hu : (Node.e (NodeE.bvar jb)).units = 6 := rfl
    rw [hu] at hwd; rw [hdiN]
    exact Nat.lt_of_lt_of_le (by omega) hwd
  have hjN : (u64At y.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rbp.toBitVec).toNat =
      jb - t.regs.rbp.toBitVec.toNat := by
    rw [BitVec.toNat_sub, hWn, hbpN]; omega
  have hlen : x.vs.length < 2 ^ 62 := by have := x.top.isLt; omega
  have htopN : (x.top - BitVec.ofNat 64 (4 * x.vs.length)).toNat + 4 * x.vs.length = x.top.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hsa' := StoreAcc2.of_grow hsa hy.grow
  have hsax := hsa
  rw [← h14, ← h15] at hsa' hsax
  have hS := hsa'.state
  have hB := hsa'.arena
  have hy0 := hy
  rw [← h14] at hy
  have hws : y.img.us.length ≤ 2 ^ 32 := hy.ok.arena.len ▸ hy.ok.wf2.cap_le
  have hsp' : s.regs.rsp.toBitVec.toNat + 8 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; bv_omega
  have hk64 : x.k < 2 ^ 64 := by omega
  simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  xstep 5
  ·
    xrun hk
    have hr32 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by bv_omega
    xcallRe ((ih (dd - 16) (by omega)).2) with (child x y ea)
    case frame =>
      exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [goMC_pre, child, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells,
        callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy ?_ ?_ ?_ ?_ ?_
      · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
        rw [hdiN]; exact ha32
      · exact hdeca
      · exact hbpL'
      · exact hcR
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 16 + x.lim.toNat
        rw [hr32]; omega
    case hacc => exact child_acc hy hsax hwT hrA
    case hstk =>
      show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by rw [hsp]; bv_omega]
      exact StackAt.down hstk hdd (by omega)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb hm'))))
    case hret =>
      intro s' _
      rw [goMC_post]
      refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hφ
      rw [hdiN] at hφ
      obtain ⟨hy1, hrun2, hr32', -, hxy⟩ := child_post hkn hy (c := a) hday hbpL' hcS hφ
      rw [hbp] at hrun2
      xrun hk
      xcut (.app_a f a f' ⟨st', img', vi', gen', ws', c'⟩)
      · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hbx, hge, hv,
          by rw [← h14]; exact hy1, ⟨y.st, hrun1, hrun2⟩, hf32', hr32', by rw [decodeE_ext hxy hef'']; rfl⟩
      · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, child, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
        xsep hm
  · rename_i hjk
    obtain ⟨J, hJdef⟩ : ∃ J, jb - t.regs.rbp.toBitVec.toNat = J := ⟨_, rfl⟩
    rw [hJdef] at hjN
    have hiJ : jb = t.regs.rbp.toBitVec.toNat + J := by omega
    have hJk : J < x.k := by
      simp only [BitVec.ult, decide_eq_true_eq, hjN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64] at hjk; exact hjk
    have hJn : J < x.vs.length := by omega
    obtain ⟨P, hPdef⟩ : ∃ P, x.vs.length - 1 - J = P := ⟨_, rfl⟩
    have hPJ : P + J + 1 = x.vs.length := by omega
    have hPn : P < x.vs.length := by omega
    have hargw := args_get x.toGoArgs hPn
    obtain ⟨hAs, hAd⟩ := hy.ad
    have hdw := hAd _ (by rw [args_size]; exact hPn) (by rw [← hAs, args_size]; exact hPn)
    rw [(Array.getElem?_eq_some_iff.1 hargw).2] at hdw
    obtain ⟨vw, -, -, -, hwdw, -, -⟩ := node_at hy.ok hdw
    have hwlen : (x.vs.getD P 0#32).toNat < y.img.us.length := by
      have := Node.units_pos (Node.e vw); exact Nat.lt_of_lt_of_le (by omega) hwdw
    have hN : (-(u64At y.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rbp.toBitVec)).toNat =
        (2 ^ 64 - J) % 2 ^ 64 := by
      rw [BitVec.toNat_neg, hjN]
    have hrdiN : (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat = (x.vs.getD P 0#32).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := (x.vs.getD P 0#32).isLt; omega)]
    have hdw' : y.st.decodeE (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat = some x.As[P]! := by
      rw [hrdiN, hdw]; simp only [getElem!_pos x.As P (by rw [← hAs, args_size]; exact hPn)]
    have hwlen' : (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat < y.img.us.length := by rw [hrdiN]; exact hwlen
    have hargw' : x.args[x.vs.length - 1 - (jb - t.regs.rbp.toBitVec.toNat)]? =
        some (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat := by
      rw [show x.vs.length - 1 - (jb - t.regs.rbp.toBitVec.toNat) = P by omega, hrdiN]; exact hargw
    have hJB : u64At y.img.us (s.regs.rdi.toBitVec.toNat + 2) - s.regs.rbp.toBitVec = BitVec.ofNat 64 J := by
      apply BitVec.eq_of_toNat_eq; rw [hjN, BitVec.toNat_ofNat]; omega
    have hw32 : (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat < 2 ^ 32 := by
      rw [hrdiN]; exact (x.vs.getD P 0#32).isLt
    clear hJdef hPdef hjk
    xstep 3
    rw [app_off_neg x.top _ hjN hJn htop, show x.vs.length - 1 - J = P by omega]
    clear hN
    xstep 1
    ·
      rename_i h0
      have hJ0 : J = 0 := by
        rw [hJB] at h0; exact app_neg_zero (by omega) h0
      have hrunW : Run x a (dep t) y.st y.st (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat :=
        (enter_go (d := t.regs.rbp.toBitVec.toNat) hcEy).trans (go_bvar_arg (d := t.regs.rbp.toBitVec.toNat) hvby
          (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hargw'
          (Or.inl (by omega)))
      xrun hk
      xcut (.app_a f a f' y)
      · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hbx, hge, hv, hy0, ⟨y.st, hrun1, hrunW⟩, hf32', hw32,
          hdf''⟩
      · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    xstep 2
    ·
      rename_i h0 hlb
      have hc := cut_of_jbe hy.ok hdw' hbpL hbpN hlb
      have hrunW : Run x a (dep t) y.st y.st (BitVec.setWidth 64 (x.vs.getD P 0#32)).toNat :=
        (enter_go (d := t.regs.rbp.toBitVec.toNat) hcEy).trans (go_bvar_arg (d := t.regs.rbp.toBitVec.toNat) hvby
          (by omega) hkn (by rw [args_size]; exact Nat.le_refl _) hargw'
          (Or.inr hc))
      xrun hk
      xcut (.app_a f a f' y)
      · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hbx, hge, hv, hy0, ⟨y.st, hrun1, hrunW⟩, hf32', hw32,
          hdf''⟩
      · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        xsep hm
    xrun hk
    have hr32 : (s.regs.rsp.toBitVec - 8).toNat = s.regs.rsp.toBitVec.toNat - 8 := by bv_omega
    xcallRe ((ih (dd - 16) (by omega)).2) with (child x y ea)
    case frame =>
      exact (s.regs.rsp.toBitVec ↦₆₄ t.regs.rbx.toBitVec) ∗ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗ R
    case room => exact dd - 8
    case hroom => omega
    case hD => omega
    case hmem =>
      simp only [goMC_pre, child, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells,
        callEntry, MachineData.noMem, Reg64s.get64, Reg64s.set64]
      xent
    case hal => show s.regs.rsp.toBitVec.toNat % 16 = 0; omega
    case hdf => exact hdf
    case hargs =>
      refine child_args hxok hy ?_ ?_ ?_ ?_ ?_
      · show s.regs.rdi.toBitVec.toNat < 2 ^ 32
        rw [hdiN]; exact ha32
      · exact hdeca
      · exact hbpL'
      · exact hcR
      · show x.lim.toNat ≤ (s.regs.rsp.toBitVec - 8).toNat →
          (s.regs.rsp.toBitVec - 8).toNat + 48 + dm ≤ dd - 16 + x.lim.toNat
        rw [hr32]; omega
    case hacc => exact child_acc hy hsax hwT hrA
    case hstk =>
      show StackAt (dd - 16) (s.regs.rsp.toBitVec - 8)
      rw [show s.regs.rsp.toBitVec - 8 = t.regs.rsp.toBitVec - BitVec.ofNat 64 16 by rw [hsp]; bv_omega]
      exact StackAt.down hstk hdd (by omega)
    case hend =>
      intro ra' a' s' hends hm'
      obtain ⟨rfl, h14', h15', hdf', hk'⟩ := hends
      exact Runs.done (Or.inl (exh_out (h14'.trans h14) (h15'.trans h15) hdf' (Kept.trans' hkept hk')
        (any_absorb (any_absorb hm'))))
    case hret =>
      intro s' _
      rw [goMC_post]
      refine wpS_open6 (fun st' img' vi' gen' ws' c' hφ => ?_)
      simp only [callEntry, Reg64s.get64, Reg64s.set64, afterCall] at hφ
      rw [hdiN] at hφ
      obtain ⟨hy1, hrun2, hr32', -, hxy⟩ := child_post hkn hy (c := a) hday hbpL' hcS hφ
      rw [hbp] at hrun2
      xrun hk
      xcut (.app_a f a f' ⟨st', img', vi', gen', ws', c'⟩)
      · exact ⟨⟨hsp, hbp, h12, h13, h14, h15, rfl, Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩⟩, hbx, hge, hv,
          by rw [← h14]; exact hy1, ⟨y.st, hrun1, hrun2⟩, hf32', hr32', by rw [decodeE_ext hxy hef'']; rfl⟩
      · simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
        simp only [StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, child, callEntry,
          MachineData.noMem, Reg64s.get64, Reg64s.set64] at hm
        xsep hm

/-- **The post of `st_mk_app_swk` beside the walk's other cells is `goMC`'s post**: the model's application arm
with the maker's `mkApp2` (`hrun`), the other tables kept (`TablesKeep2`), the T14 area and the cell 3840 as they
were. -/
theorem app_swk_post {V : Tables2} {dm dd : Nat} (keep : TablesKeep2 V) {x : GoMArgs V} {t s' : MachineData}
    {y : Mid V} (hy : MidOK x t.regs.r14.toBitVec y) {f' a' : Nat} {ef' ea' : Expr}
    (hf' : y.st.decodeE f' = some ef') (ha' : y.st.decodeE a' = some ea')
    (hrun : ∀ r st', y.st.mkApp2 f' a' = some (r, st') →
      instRevGoF2 memoNever x.args x.vs.length x.k t.regs.rdi.toBitVec.toNat t.regs.rbp.toBitVec.toNat
        { st := x.st } = some (r, { st := st' }))
    {B S : BitVec 64} (hB : B = t.regs.r15.toBitVec) (hS : S = t.regs.r14.toBitVec) :
    ((∃∗ st' : Store, ∃∗ img' : StoreImg2,
      ⌜y.st.mkApp2 f' a' = some (s'.regs.rax.toBitVec.toNat, st') ∧ StoreImgOK2 st' img' ∧ Grow2 y.img img'⌝ ∗
        StoreCells2 B S img') ∗
      (V.cells S y.vi ∗ WalkCellsM S x.toGoArgs y.gen y.ws y.c48)) ⊢ (goMC V dm false dd).post x t s' := by
  intro h hh
  rw [sepExists_sepConj_left] at hh
  obtain ⟨st', hh⟩ := hh
  dsimp only at hh
  rw [sepExists_sepConj_left] at hh
  obtain ⟨img', hh⟩ := hh
  dsimp only at hh
  rw [sepConj_assoc, pure_sepConj] at hh
  obtain ⟨⟨hmk, hok', hgr⟩, hh⟩ := hh
  obtain ⟨hwf', hxt, -⟩ := mkApp2_spec hy.ok.wf hf' ha' hmk
  have hy' := hy.step hok' (keep.app hmk hy.ok hok' hgr hy.vok) hy.vacc hgr hwf' hxt
  rw [goMC_post]
  refine ⟨st', img', y.vi, y.gen, y.ws, y.c48, ?_⟩
  dsimp only
  rw [pure_sepConj]
  refine ⟨⟨hrun _ _ hmk, hy'.ok, hy'.vok, hy'.vacc, hy'.grow, hy'.wl, hy'.mi, hy'.sl, hy'.c48,
    fun h => absurd h (by decide)⟩, ?_⟩
  rw [← hB, ← hS]; exact hh

set_option maxHeartbeats 4000000 in
theorem r_app_a {k : Nat} (hk : XInfixAt code_inst_rev_go_p k) {V : Tables2} {dm dd : Nat} (cal : CalleesM V dm)
    (x : GoMArgs V) (R : SepProp) (ra : Int64) (t : MachineData)
    (hargs : (goMC V dm false dd).args x t.noMem) (hacc : (goMC V dm false dd).acc x t.noMem)
    (hstk : StackOK dd t) (hal : t.regs.rsp.toBitVec.toNat % 16 = 8) (hdd : dd < 2 ^ 64) (f a f' : Nat)
    (y : Mid V) :
    (cuts V dm dd x R ra t).Region ((goMC V dm false dd).Outcome dd x R ra t) (.app_a f a f' y) := by
  xenter hk
  obtain ⟨⟨hsp, hbp, h12, h13, h14, h15, hdf, hkept⟩, hbx, hge, hv, hy, ⟨st1, hrun1, hrun2⟩, hf32', hax32,
    hdf''⟩ := hpre
  dsimp only [goMC] at hargs hacc
  obtain ⟨hok, hvok, hAD, hkn, -, -, htop, -, hdec, hbpL, hcut, hwl, hwb, -, hmi2, hsl, hlim, hrsp, -⟩ := hargs
  obtain ⟨hsa, hva, hwT, hrA⟩ := hacc
  have hdd' := hrsp hge
  obtain ⟨hf, ha, ef, ea, hdf', hda', -⟩ := app_kids hok.wf hv hdec
  simp only [Handle] at hf ha
  have hE1 := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hok.wf hAD hdf' hrun1
  obtain ⟨-, -, -, ea', hea'⟩ := enter_spec' (by rw [args_size]; exact Nat.le_refl _) hkn hbpL hE1.1 hE1.2.2.1
    (decodeE_ext hE1.2.1 hda') hrun2
  have hsay := StoreAcc2.of_grow hsa hy.grow
  rw [← h14, ← h15] at hsay
  have hy0 := hy
  rw [← h14] at hy
  have hS := hsay.state
  have hB := hsay.arena
  have hT := hsay.tapp
  have hsp' : s.regs.rsp.toBitVec.toNat + 8 = t.regs.rsp.toBitVec.toNat := by rw [hsp]; bv_omega
  obtain ⟨hf2, hfw, -⟩ := ConLecheX86.F2.Prove.Store.MkApp.kid_facts2 hy.ok hdf''
  have hsl := ConLecheX86.F2.Prove.Store.MkApp.slot_facts2 hy.ok (by omega)
  have hws : y.img.us.length ≤ 2 ^ 32 := hy.ok.arena.len ▸ hy.ok.wf2.cap_le
  have hlen : y.img.tapp.slots.length = y.img.tapp.n := hy.ok.tapp.len
  have hpow : y.img.tapp.n ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hy.ok.tapp.lg_le
  have hrd : RdOK s.regs.rsp.toBitVec 16 := by
    have := StackOK.rd hstk hdd (j := 8) (n := 16) (by omega) (by omega)
    rwa [show t.regs.rsp.toBitVec - BitVec.ofNat 64 8 = s.regs.rsp.toBitVec by rw [hsp]; bv_omega] at this
  obtain ⟨ef'', hef''⟩ := Option.isSome_iff_exists.1 hdf''
  have h8 : 8 ≤ dd := by omega
  simp only [AppMem, MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
  xstep
  xstep
  generalize hK : s.regs.rax.toBitVec <<< 32 + s.regs.rbx.toBitVec = K
  have hkey : K = pack f' s.regs.rax.toBitVec.toNat := hK ▸ key_lea hbx rfl hf32' hax32
  clear hK
  xrun hk
  have hhome : y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' s.regs.rax.toBitVec.toNat)) < y.img.tapp.n :=
    HotImg.home_lt _ _ hy.ok.tapp.lg_pos hy.ok.tapp.lg_le
  have hdx : (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)).toNat = y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' s.regs.rax.toBitVec.toNat)) := by
    rw [hkey]; exact ConLecheX86.Hand.Prove.Store.HomeRange.home_rdx_limit y.img.tapp _ (Nat.le_of_lt hy.ok.tapp.limit_lt) hy.ok.tapp.lg_le
  have hidx : ((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4 = y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' s.regs.rax.toBitVec.toNat)) := by
    rw [BitVec.toNat_mul, hdx]; simp only [BitVec.toNat_ofNat]
    omega
  have hv3 : (y.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32).toNat + 3 ≤ y.img.us.length := by
    rw [hidx]; exact hsl _ hhome
  have h2' : (BitVec.setWidth 64 (y.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32)).toNat + 3 ≤
      y.img.us.length := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by
      have := (y.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32).isLt; omega)]
    exact hv3
  have hb4 : ((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4 < y.img.tapp.slots.length := by rw [hidx, hlen]; exact hhome
  have hslot : y.img.tapp.slot (y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' s.regs.rax.toBitVec.toNat))) =
      (BitVec.setWidth 64 (y.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32)).toNat := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat, hidx]; rfl
  generalize hvs : y.img.tapp.slots.getD (((BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
      (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)) * 4#64).toNat / 4) 0#32 = v at hv3 hslot
  xrun hk
  have hw1 : (BitVec.setWidth 64 v).toNat + 1 + 1 < y.img.us.length := by
    rw [ConLecheX86.F2.Prove.Store.MkApp.zext_toNat]; omega
  rw [hvs]
  xstep 2
  ·
    rename_i hne
    have hNA : ConLecheX86.F2.Prove.Store.MkApp.NotApp y.img.us (BitVec.setWidth 64 v).toNat f'
        s.regs.rax.toBitVec.toNat := app_notApp_of_u64 hkey hf32' hax32 hne
    clear hne
    xrun hk
    refine exit_runs (fun m hm => ?_)
    refine Contract.Meets.use (cal.appSwk.mono_room (Nat.zero_le dd) hdd)
      (x := (⟨⟨y.st, y.img, f', s.regs.rax.toBitVec.toNat⟩, 0⟩ : ConLecheX86.F2.Prove.Store.MkApp.SwkArgs))
      (R := (V.cells s.regs.r14.toBitVec y.vi ∗ WalkCellsM s.regs.r14.toBitVec x.toGoArgs y.gen y.ws y.c48) ∗ R)
      (ra := ra) ?_ ?_ ?_ ?_ ?_
    · refine ConLecheX86.Prove.Kept.Tail.call_of_heap ?_ hdf (by omega) ?_
      · show (s.regs.rsp.toBitVec + 8#64).toNat % 16 = 8
        rw [← hsp]; exact hal
      · show m ⊨ ((s.regs.rsp.toBitVec + 8#64) ↦₆₄ ra.toBitVec) ∗
          memRegion (s.regs.rsp.toBitVec + 8#64 - BitVec.ofNat 64 dd) dd ∗ _
        have hm' := app_fold2 h8 hdd _ _ _ hm
        simp only [ConLecheX86.F2.Prove.Store.MkApp.mkAppSwkC2, ConLecheX86.F2.Prove.Store.MkApp.mkAppC2,
          StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells, MachineData.noMem]
        xsep hm'
    · refine ⟨hy.ok, hdf'', by rw [hea']; rfl, hkey, rfl, ?_, Nat.two_pow_pos _, ?_, ?_,
        fun e he => absurd he (Nat.not_lt_zero e)⟩
      · show (BitVec.ofInt 64 ((BitVec.unsigned (11400714819323198485#64 * K) *
        (BitVec.ofNat 64 y.img.tapp.limit).unsigned) >>> 64)).toNat = y.img.tapp.walk (y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' s.regs.rax.toBitVec.toNat))) 0
        rw [hdx]; simp only [HotImg.walk, Nat.add_zero]; exact (Nat.mod_eq_of_lt hhome).symm
      · show (BitVec.setWidth 64 v).toNat = y.img.tapp.slot (y.img.tapp.walk (y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' s.regs.rax.toBitVec.toNat))) 0)
        simp only [HotImg.walk, Nat.add_zero]; rw [Nat.mod_eq_of_lt hhome]; exact hslot.symm
      · intro _
        simp only [ConLecheX86.F2.Prove.Store.MkApp.Args.slotAt, HotImg.walk, Nat.add_zero]
        rw [Nat.mod_eq_of_lt hhome, hslot]; exact hNA
    · exact hsay
    · show StackAt dd (s.regs.rsp.toBitVec + 8#64)
      rw [← hsp]; exact hstk
    · intro st hst
      refine Eventually.done _ (Or.inl (ConLecheX86.Prove.Kept.Tail.outcome_tail hst ?_ ⟨rfl, hbp, h12, h13, h14, h15⟩
        (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) ?_ (fun _ _ => trivial) ?_))
      · apply UInt64.toBitVec_inj.mp
        exact hsp.symm
      · intro s'
        exact app_swk_post cal.keep (t := t.noMem) hy0 hef'' hea'
          (fun r st' hmk => go_app_run hv hf ha hrun1 hrun2 hmk) (congrArg UInt64.toBitVec h15)
          (congrArg UInt64.toBitVec h14)
      · intro a' s' he
        obtain ⟨he1, -, he14, he15, hedf, hek⟩ := he
        exact ⟨he1, he14.trans h14, he15.trans h15, hedf, Kept.trans' (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hek⟩

  ·
    rename_i hq
    rw [hkey] at hq
    obtain ⟨h1, h2⟩ := pack_units hq hf32' hax32
    clear hq
    rw [← hslot] at h1 h2
    have h2' : y.img.us.getD (y.img.tapp.slot (y.img.tapp.home (ConLecheX86.Hand.Prove.Store.HomeRange.rangeKey y.img.tapp (pack f' s.regs.rax.toBitVec.toNat))) + 2) 0 =
        BitVec.ofNat 32 s.regs.rax.toBitVec.toNat := h2
    have hmk := home_hit hy.ok hhome hf32' hax32 hf2 h1 h2'
    have hr := go_app_run hv hf ha hrun1 hrun2 hmk
    rw [hslot] at hr
    xrun hk
    xend
    refine ret_app (c := t.regs.rbx.toBitVec) hdd h8 y hsp
      (by show s.regs.rsp.toBitVec + 16#64 = t.regs.rsp.toBitVec + 8#64; rw [hsp]; bv_omega) hdf
      ⟨rfl, hbp, h12, h13, h14, h15⟩ (Kept.trans' hkept ⟨rfl, rfl, rfl, rfl⟩) hr hy0 ?_
    show m ⊨ _
    simp only [MidCells, StoreCells2, HotCellsApp2, HotCells, WalkCellsM, WalkCells, StateCells]
    rw [← h14, ← h15]
    xsep hm

end ConLecheX86.F2.Prove.Walk.GoP
