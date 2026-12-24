import ConLecheX86.F2.Again.GiveUpHead
import ConLecheX86.F2.Again.GiveUpPure
import ConLecheX86.F2.Again.SecondFront
import ConLecheX86.F2.Again.AtGoProof
import ConLecheX86.F2.Again.HeadFrame
import ConLecheX86.F2.Compose.FrPost.AreasZero
import ConLecheX86.F2.Compose.HostPartPlaces

open Kraken.X64

open X86WP X86WP.Heap X86WP.Mech SepProp
open ConLecheX86.Check (CallArgs)
open ConLecheX86.Model ConLecheX86.Model.Store ConLecheX86.Prove.Store
open ConLecheX86.Prove.F9.ClCheck (Wof Lof padOf)
open ConLecheX86.Prove.F9.Top (FrontGhost)
open ConLecheX86.Prove.Exit (Saved ExitCells)
open ConLecheX86.F2.Prove.F9.ClCheck.ELM (mapOf)
open ConLecheX86.F2.Prove.F0.LayoutMap (small)
open ConLecheX86.F2.Compose.ValueM (mapAtOf mapAtOf_M)
open ConLecheX86.F2.Compose.Supply.HclImcMAt (MMi)
open ConLecheX86.F2.Compose.HostT2 (FrontAt viewImg Placed)
open ConLecheX86.F2.Compose.FrPost.AreasZero
open ConLecheX86.Prove.F0.Layout (zeroAreas at')
open ConLecheX86.Isa.Loose

namespace ConLecheX86.F2.Again

/-! ## The zero areas -/

/-- One of the zero areas. -/
theorem zeroAreas_one {S : BitVec 64} : ∀ {l : List (Nat × Nat)} {q : Nat × Nat}, q ∈ l → zeroAreas S l ⊢ zeroAreas S [q] ∗ anyHeap
  | [], _, hq => absurd hq List.not_mem_nil
  | r :: l, q, hq => by
    rw [cons_area S r l]
    rcases List.mem_cons.mp hq with rfl | hq
    · exact sepConj_mono_right (entails_anyHeap _)
    · exact drop_left (zeroAreas_one hq)

/-- A zero area as words. -/
theorem zeroArea_words {S : BitVec 64} {q : Nat × Nat} (h : q.2 % 8 = 0) : zeroAreas S [q] = ((S + BitVec.ofNat 64 q.1) ↦₆₄* List.replicate (q.2 / 8) 0#64) := by
  obtain ⟨o, n⟩ := q
  exact (words_area S o (n / 8) n (by have h' : n % 8 = 0 := h; lia)).symm

set_option maxRecDepth 100000 in
theorem restart_numbers : ∀ q ∈ restartAreas.filter (fun q => q.1 ≠ bvarOff), q.2 % 8 = 0 ∧ (q ∈ smallNumbers ∨ q = (6979325952, 134217728 + ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES + 16777216)) := by decide

set_option maxRecDepth 100000 in
theorem three_in : ∀ q ∈ [(6979325952, 134217728), (6979325952 + 134217728, ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), (6979325952 + (134217728 + ConLecheX86.Hand.Prove.F0.WkLayout.C_WKA_BYTES), 16777216)],
    q ∈ smallNumbers := by decide

/-- **Each area of the routine is zero at the first start.** -/
theorem area_of_areasZ {a : CallArgs} {m0 : DataMem} (hs : mapOf a = small (Lof a)) (h : m0 ⊨ AreasZ a ∗ anyHeap) :
    ∀ q ∈ restartAreas.filter (fun q => q.1 ≠ bvarOff), m0 ⊨ ((Wof a + BitVec.ofNat 64 q.1) ↦₆₄* List.replicate (q.2 / 8) 0#64) ∗ anyHeap := by
  intro q hq
  obtain ⟨h8, hq'⟩ := restart_numbers q hq
  rw [← zeroArea_words h8]
  refine Satisfies.mono (drop_right ?_) h
  unfold AreasZ zeroList
  rcases hq' with hq' | rfl
  · exact zeroAreas_one (List.mem_cons_of_mem _ (by rw [hs, tableAreas_small]; exact hq'))
  · exact ConLecheX86.F2.Compose.FrPost.AreasZero.x2_wka _ (fun q hq => List.mem_cons_of_mem _ (by rw [hs, tableAreas_small]; exact three_in q hq))

/-- **The instantiation memo is zero at the first start.** -/
theorem memo_of_areasZ {a : CallArgs} {m0 : DataMem} {n : Nat} (hs : mapOf a = small (Lof a)) (h : m0 ⊨ AreasZ a ∗ anyHeap) (hn : n = (instArea (mapOf a) a.b.size).2) :
    m0 ⊨ ((Wof a + BitVec.ofNat 64 570425344) ↦₆₄* List.replicate (n / 8) 0#64) ∗ anyHeap := by
  have e : (instArea (mapOf a) a.b.size) = (570425344, n) := by
    rw [hn]
    exact Prod.ext (by rw [hs]; exact (instArea_small _ _).1) rfl
  have h8 : n % 8 = 0 := by rw [hn]; exact Nat.mul_mod_right _ _
  rw [show ((Wof a + BitVec.ofNat 64 570425344) ↦₆₄* List.replicate (n / 8) 0#64) = zeroAreas (Wof a) [(570425344, n)] from (zeroArea_words (q := (570425344, n)) h8).symm, ← e]
  refine Satisfies.mono (drop_right ?_) h
  unfold AreasZ zeroList
  exact zeroAreas_one List.mem_cons_self

/-! ## The places -/

section Places
variable [XHost]

/-- **The names' handles, DECL, BLOCK and ORDER at the small map's numbers.** -/
structure FourAt (p : Places) : Prop where
  nh : 8192 + 4 * p.nh ≤ 2490368
  db : p.db = p.S + BitVec.ofNat 64 738197504
  dl : p.dl ≤ 134217728
  bb : p.bb = p.S + BitVec.ofNat 64 872415232
  bl : p.bl ≤ 33554432
  ob : p.ob = p.S + BitVec.ofNat 64 905969664
  ol : p.ol ≤ 16777216

/-- They by offsets. -/
def fourOffs (p : Places) : List (Nat × Nat) := [(8192, 4 * p.nh), (738197504, p.dl), (872415232, p.bl), (905969664, p.ol)]

def fourMax : List (Nat × Nat) := [(8192, 2482176), (738197504, 134217728), (872415232, 33554432), (905969664, 16777216)]

omit [XHost] in
theorem FourAt.parts {p : Places} (h : FourAt p) : frameParts p = offs p.S (fourOffs p) := by
  unfold frameParts fourOffs offs
  rw [h.db, h.bb, h.ob]; rfl

omit [XHost] in
theorem FourAt.shrunk {p : Places} (h : FourAt p) : Shrunk (fourOffs p) fourMax :=
  ⟨⟨rfl, by have := h.nh; show 4 * p.nh ≤ 2482176; lia⟩, ⟨rfl, h.dl⟩, ⟨rfl, h.bl⟩, ⟨rfl, h.ol⟩, trivial⟩

set_option maxRecDepth 100000 in
theorem four_beside : ∀ p ∈ headMax, ∀ q ∈ fourMax, Beside p q := by decide

theorem fourMax_in : ∀ q ∈ fourMax, q.1 + q.2 ≤ 922746880 := by decide

variable {a : CallArgs} {E : (MMi a).I.G → Prop} {q : FrontGhost (MMi a).I} {ws : List (BitVec 64)} {w : Saved} {v : BitVec 64} {W : Nat → Prop} {hF : Heap} {m0 mg : DataMem}

/-- The region from the state block on lies in the call's region: the pad bytes stand in front of it. -/
theorem in_call (h : GaveUp a E q ws w v W hF m0 mg) {x : BitVec 64} (hx : InRegion (Wof a) (Lof a) x) : InRegion a.work a.wlen x := by
  have hb : (padOf a.work).toNat + 2097152 ≤ a.wlen := h.boot
  have hs : a.work.toNat + a.wlen ≤ 2 ^ 64 := h.slice
  have hL : Lof a = a.wlen - (padOf a.work).toNat := rfl
  have e1 := (ConLecheX86.Prove.F9.ClCheck.wbase_aligned a.work a.wlen hs (by lia)).1
  have eW : Wof a = a.work + padOf a.work := rfl
  rw [eW, hL] at hx
  unfold InRegion at hx ⊢
  rw [BitVec.toNat_sub, e1] at hx
  rw [BitVec.toNat_sub]
  have h1 := x.isLt
  have h2 := a.work.isLt
  lia

/-- **What neither fold nor restart may touch is no part of what `cl_again` works on.** -/
theorem untouched_apart (h : GaveUp a E q ws w v W hF m0 mg) (hp : HeadPure a q ws mg) {f : Found} {Rst : SepProp} {t : MachineData} (hok : (headOf a q ws w v f Rst).OK t) {hX : Heap}
    (hx : (headOf a q ws w v f Rst).mem.holds hX) (hin : ∀ x, hX.phys x ≠ none → InRegion (Wof a) (Lof a) x) (h4 : FourAt (placesOf a q)) {x : BitVec 64} (hu : Untouched (placesOf a q) x) :
    ¬ MemOwn (headOf a q ws w v f Rst) x := by
  intro hm
  have hphys := ((owns_mem _ hX hx).1 x).mp hm
  rcases hu with hu | ⟨r, hr, hxr⟩
  · exact hu (in_call h (hin x hphys))
  · obtain ⟨hS, hL, -⟩ := h.nums
    have hA := hp.arena h
    obtain ⟨-, hins⟩ := heads_beside hp.shrunk hA
    obtain ⟨l1, l2, l3, l4⟩ := hp.lens
    have p1 : 2 ^ (imgAt a q).tapp.lg ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) hp.tapp.2
    have p2 : 2 ^ (imgAt a q).tlam.lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tlam.2
    have p3 : 2 ^ (imgAt a q).tpi.lg ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hp.tpi.2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsb, -, -, hsa, hsl, hsp, hsg⟩ := hok.args
    have lus : f.us.length = (imgAt a q).us.length := hsb.len
    have lsa : f.sa.length = (imgAt a q).tapp.slots.length := hsa.len
    have lsl : f.sl.length = (imgAt a q).tlam.slots.length := hsl.len
    have lsp : f.sp.length = (imgAt a q).tpi.slots.length := hsp.len
    have lsg : f.sg.length = (genAt a q).slots.length := hsg.len
    have ho := owns_heads (Wof a) (v := v) (n := memoBytes (ws.getD 80 0#64)) (us := f.us) (sa := f.sa) (sl := f.sl) (sp := f.sp) (sg := f.sg) (by lia) (by lia) (by lia) (by lia)
      hok.len h.len
    rw [headMem_eq hp] at hx
    have hl := ((ho hX hx).1 x).mpr hphys
    rw [lus, lsa, lsl, lsp, lsg] at hl
    rw [h4.parts] at hr
    refine apart_off (N := Lof a) hS hins (fun p hp' => ?_) (fun p hp' r' hr' => ?_) x hl ⟨r, hr, hxr⟩
    · obtain ⟨s, hs, e1, e2⟩ := h4.shrunk.mem p hp'
      have := fourMax_in s hs
      lia
    · obtain ⟨s, hs, e1, e2⟩ := h4.shrunk.mem r' hr'
      have hs1 := fourMax_in s hs
      rcases List.mem_append.mp hp' with hp' | hp'
      · obtain ⟨u, hu, e3, e4⟩ := hp.shrunk.mem p hp'
        have hb := four_beside u hu s hs
        unfold Beside at hb ⊢
        lia
      · rw [List.mem_singleton.mp hp']
        exact Or.inr (by show r'.1 + r'.2 ≤ 10267656192; lia)

/-- **By the call's map**, where it is the small one. -/
theorem fourAt_of_placed (hs : mapOf a = small (Lof a)) {nus : Nat} (h : Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length nus (viewImg a q.g0).hs.length) : FourAt (placesOf a q) := by
  have h1 := h.db
  have h2 := h.dlen
  have h3 := h.bb
  have h4 := h.blen
  have h5 := h.ob
  have h6 := h.olen
  have e1 : (small (Lof a)).decl = 738197504 := rfl
  have e2 : (small (Lof a)).cDecl = 4194304 := rfl
  have e3 : (small (Lof a)).block = 872415232 := rfl
  have e4 : (small (Lof a)).cBlock = 4194304 := rfl
  have e5 : (small (Lof a)).order = 905969664 := rfl
  rw [hs, e1] at h1
  rw [hs, e2] at h2 h6
  rw [hs, e3] at h3
  rw [hs, e4] at h4
  rw [hs, e5] at h5
  exact ⟨h.hlen, h1, by show 8 * q.d.dw.length ≤ 134217728; lia, h3, by show 8 * q.d.bw.length ≤ 33554432; lia, h5, by show 4 * q.os.length ≤ 16777216; lia⟩

/-! ## The theorem -/

/-- **From the give-up to the comparison with the first start.** What `cl_again` works on lies in the call's work region; `hR` is all the rest but the return cell, as it is. -/
theorem giveUp_since {t : MachineData} {ra : BitVec 64} (h : GaveUp a E q ws w v W hF m0 mg) (hE : AtEntry a q.g0) (hA : AtReadingQ a q) (hwr : WrOK (Wof a) (Lof a)) (hre : RdOK w.ersp 8)
    (h14 : t.regs.r14.toBitVec = Wof a) (h15 : t.regs.r15.toBitVec = ConLecheX86.F2.Prove.F9.ClCheck.ELM.B a) (hdf : t.df = false)
    (hz : m0 ⊨ AreasZ a ∗ anyHeap)
    {nus : Nat} (hpl : Placed a q.d.db q.d.dw.length q.d.bb q.d.bw.length q.ob q.os.length nus (viewImg a q.g0).hs.length) (hkept : ∀ r ∈ frameParts (placesOf a q), ∀ x, InRegion r.1 r.2 x → ¬ W x.toNat) (hcell : mg ⊨ (w.ersp ↦₆₄ ra) ∗ anyHeap)
    (hout : ∀ x, InRegion w.ersp 8 x → ¬ InRegion a.work a.wlen x) :
    ∃ (f : Found) (Rst : SepProp) (hR : Heap), (headOf a q ws w v f Rst).OK t ∧ Since (headOf a q ws w v f Rst) (placesOf a q) m0 mg hR ∧
      mg ⊨ (headOf a q ws w v f Rst).mem ∗ ((w.ersp ↦₆₄ ra) ∗ exactly hR) ∧ ∀ y, MemOwn (headOf a q ws w v f Rst) y → InRegion a.work a.wlen y := by
  obtain ⟨hp, hmemo⟩ := headPure h hE hA
  obtain ⟨f, Rst, hX, hok, hx, hkm, hin, hsat, r, rfl⟩ := giveUp_head a E q ws w v W hF m0 mg t h hp hwr hre h14 h15 hdf
  have hown : ∀ y, MemOwn (headOf a q ws w v f (exactly r)) y → InRegion a.work a.wlen y := fun y hm => in_call h (hin y (((owns_mem _ hX hx).1 y).mp hm))
  have hsep : ∀ x, InRegion (headOf a q ws w v f (exactly r)).w.ersp 8 x → ¬ MemOwn (headOf a q ws w v f (exactly r)) x := fun x hx' hm => hout x hx' (hown x hm)
  obtain ⟨hR, h1, h2⟩ := head_frame (Satisfies.mono (sepConj_mono_right (entails_anyHeap _)) hsat) hcell hsep
  refine ⟨f, exactly r, hR, hok, ⟨rfl, rfl, ?_, ?_, rfl, h.block, area_of_areasZ hp.small hz, ?_, Satisfies.mono (drop_right front_units) h.front, single_exactly r, h.keys,
    fun x hu => hu.elim h.outside fun ⟨r, hr, hx⟩ => h.out x (hkept r hr x hx), fun x hu hm => h2 x hm (untouched_apart h hp hok hx hin (fourAt_of_placed hp.small hpl) hu)⟩, h1, hown⟩
  · show Wof a + BitVec.ofNat 64 (mapAtOf a).M.inst = ws.getD 115 0#64
    rw [mapAtOf_M h.el, hp.small]; exact hp.memo.symm
  · show (instArea (mapAtOf a).M a.b.size).2 = memoBytes (ws.getD 80 0#64)
    rw [mapAtOf_M h.el]; exact hmemo.symm
  have h3 := memo_of_areasZ hp.small hz hmemo
  show m0 ⊨ ((ws.getD 115 0#64) ↦₆₄* List.replicate (memoBytes (ws.getD 80 0#64) / 8) 0#64) ∗ anyHeap
  rw [hp.memo]
  exact h3

end Places

end ConLecheX86.F2.Again
