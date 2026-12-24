import ConLecheX86.F2.Compose.SketchC
import ConLecheX86.F2.Check.TwoStepLemmas
import ConLecheX86.Isa.LinkTop
import ConLecheX86.Hand.Own.Weak
import ConLecheX86.Hand.Own.PinCells

open Kraken.X64

open X86WP X86WP.Mech X86WP.Heap SepProp
open ConLecheX86.Check
open ConLecheX86.Check.V2 (ParseConcl ParseConclFirst ParseStepAt ReturnedParse callPostParse PARSED PARSE_ENTRY)
open ConLecheX86.Engine (xhostOf callStepIn_of_step1C stackOK_entry mem_At_len not_mem_At_nil)
open ConLecheX86.Engine.TopHeap (roPart refresh)

namespace ConLecheX86.F2.Compose.LinkB

/-! ## 1. The work region's bytes at the return -/

/-- The bytes of `g` at the work region of `a`, in order. -/
def workOf (a : CallArgs) (g : BitVec 64 → BitVec 8) : List (BitVec 8) :=
  List.ofFn (fun i : Fin a.wlen => g (a.work + BitVec.ofNat 64 i.val))

theorem workOf_length (a : CallArgs) (g : BitVec 64 → BitVec 8) : (workOf a g).length = a.wlen :=
  List.length_ofFn

/-- The read-write region heap of `g` is the byte heap of `workOf`. -/
theorem regionHeap_eq_bytesK (a : CallArgs) (g : BitVec 64 → BitVec 8) :
    regionHeap a.work a.wlen g = Heap.bytesK .rw a.work (workOf a g) := by
  unfold regionHeap Heap.bytesK
  congr 1
  funext x
  by_cases hx : (x - a.work).toNat < a.wlen
  · have hx' : (x - a.work).toNat < (workOf a g).length := by rw [workOf_length]; exact hx
    rw [dif_pos hx', if_pos (show InRegion a.work a.wlen x from hx)]
    have hx2 : a.work + BitVec.ofNat 64 (x - a.work).toNat = x := by ((try simp -implicitDefEqProofs only [bitvec_to_nat] at *) <;> lia)
    have he : (workOf a g)[(x - a.work).toNat] = g x := by
      simp only [workOf, List.getElem_ofFn]; exact congrArg g hx2
    rw [he]
  · have hx' : ¬ (x - a.work).toNat < (workOf a g).length := by rw [workOf_length]; exact hx
    rw [dif_neg hx', if_neg (show ¬ InRegion a.work a.wlen x from hx)]

/-- The work region's cells of `callPre`, refreshed with `g`, hold `workOf a g`. -/
theorem holds_refresh_workOf {a : CallArgs} {g : BitVec 64 → BitVec 8} {h : Heap}
    (hh : (pointsToBytes a.work (List.replicate a.wlen 0#8)).holds h) :
    (pointsToBytes a.work (workOf a g)).holds (refresh h g) := by
  obtain ⟨hl, rfl⟩ := pointsToBytes_holds.mp hh
  rw [ConLecheX86.Engine.TopHeap.refresh_bytesK_rw, List.length_replicate, regionHeap_eq_bytesK]
  rw [List.length_replicate] at hl
  exact pointsToBytes_holds.mpr ⟨by rw [workOf_length]; exact hl, rfl⟩

theorem callPostParse_of_callPre [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {h : Heap}
    (g : BitVec 64 → BitVec 8) (hh : (callPre code ro k0 k1 a).holds h) :
    (callPostParse code ro k0 k1 a (workOf a g)).holds (refresh h g) := by
  unfold callPre at hh
  unfold callPostParse
  exact ConLecheX86.Engine.TopHeap.holds_refresh_sepConj hh
    (fun _ h => ConLecheX86.Engine.TopHeap.holds_refresh_ro (ROPlain.pointsToBytesRO _ _) h)
    (fun _ h => ConLecheX86.Engine.TopHeap.holds_refresh_sepConj h
      (fun _ h => ConLecheX86.Engine.TopHeap.holds_refresh_ro (ROPlain.pointsToBytesRO _ _) h)
      (fun _ h => ConLecheX86.Engine.TopHeap.holds_refresh_sepConj h (fun _ h => holds_refresh_workOf h)
        (fun _ h => ConLecheX86.Engine.TopHeap.holds_refresh_ro
          (ConLecheX86.Engine.TopHeap.roPlain_textImage code ro k0 k1) h)))

/-! ## 2. What the bridge reads of the returned memory -/

/-- A memory that holds `callPostParse a w` beside anything holds `w` in the work region. -/
theorem workBytes_of_sat [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {m : Mem 64}
    {w : List (BitVec 8)} (hw : w.length = a.wlen)
    (h : m ⊨ callPostParse code ro k0 k1 a w ∗ anyHeap) :
    ConLecheX86.F2.Entries.WorkBytes m a w := by
  obtain ⟨_, ⟨_, _, _, rfl, ⟨_, _, hdI, rfl, _, ⟨_, _, hdP, rfl, _, ⟨W, _, _, rfl, hW, _⟩⟩⟩, _⟩, hk⟩ := h
  have hkW : W.KMatches m := ((hk.union_left.union_right hdI).union_right hdP).union_left
  obtain ⟨hl, rfl⟩ := pointsToBytes_holds.mp hW
  exact ⟨hw, fun i hi => hkW _ _ (Heap.bytesK_phys_at .rw a.work w i hi hl)⟩

/-- A memory that holds `callPostParse a w` beside anything holds the pin data and the image beside anything. -/
theorem pinsImage_of_sat [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {m : Mem 64}
    {w : List (BitVec 8)} (h : m ⊨ callPostParse code ro k0 k1 a w ∗ anyHeap) :
    m ⊨ pointsToBytesRO a.pins (bytesOf a.pb) ∗ textImage code ro k0 k1 ∗ anyHeap := by
  refine Satisfies.mono ?_ h
  unfold callPostParse
  have e : (pointsToBytesRO a.inp (bytesOf a.b) ∗ pointsToBytesRO a.pins (bytesOf a.pb) ∗
      pointsToBytes a.work w ∗ textImage code ro k0 k1) ∗ anyHeap =
      pointsToBytesRO a.pins (bytesOf a.pb) ∗ textImage code ro k0 k1 ∗
        ((pointsToBytesRO a.inp (bytesOf a.b) ∗ pointsToBytes a.work w) ∗ anyHeap) := by ac_rfl
  rw [e]
  exact sepConj_mono_right (sepConj_mono_right (fun _ _ => trivial))

/-! ## 3. The link of `cl_parse`'s contract -/

section Link

variable [Host] {code ro : Program} {k0 k1 : Nat} {a : CallArgs} {t : MachineData}

theorem parseConcl_of_meets {α : Type} {c : Contract α} {x : α}
    {P : CallArgs → List (BitVec 8) → Prop} {R : SepProp} {ra : Int64}
    (hM : @Contract.Meets α (xhostOf code ro k0 k1 a t) c STACK_ROOM (Kraken.Labels.label! PARSE_ENTRY))
    (hpre : c.pre x t.noMem = callPre code ro k0 k1 a)
    (hargs : c.args x t.noMem)
    (hacc : c.acc x t.noMem)
    (hends : ∀ p s, ¬ c.ends x t.noMem p s)
    (hres : ∀ s : MachineData, c.res x t.noMem s.noMem →
      1 ≤ s.regs.rax.toNat ∧ s.regs.rax.toNat ≤ 4)
    (hP : ∀ (s : MachineData) (m : Mem 64) (w : List (BitVec 8)), w.length = a.wlen →
      s.regs.rax.toBitVec = PARSED →
      (m ⊨ c.post x t.noMem s.noMem ∗ anyHeap) → (m ⊨ callPostParse code ro k0 k1 a w ∗ anyHeap) → P a w)
    (hcall : Kraken.X64.SysV.Call STACK_ROOM (Satisfies (callPre code ro k0 k1 a ∗ R)) ra t) :
    ConLecheX86.Hand.Own.Weak.ParseConclIn P code ro k0 k1 a R ra t := by
  classical
  obtain ⟨halign, hdf, x0, y0, hu0, hd0, hx0, u0, v0, hu0', hd0', hres0, hsat0⟩ := hcall
  obtain ⟨_, ⟨h₁, h₂, hd12, rfl, hpre1, hR2⟩, hk0⟩ := hsat0
  have hcall' : Kraken.X64.SysV.Call STACK_ROOM
      (Satisfies (c.pre x t.noMem ∗ exactly ((roPart h₁).union h₂))) ra t := by
    rw [hpre]
    refine ⟨halign, hdf, x0, y0, hu0, hd0, hx0, u0, v0, hu0', hd0', hres0, ?_⟩
    exact ⟨_, ⟨h₁, _, ConLecheX86.Engine.TopHeap.disjoint_roPart hd12, rfl, hpre1, rfl⟩,
      ConLecheX86.Engine.TopHeap.kmatches_of_phys (ConLecheX86.Engine.TopHeap.union_roPart_phys h₁ h₂) hk0⟩
  have hrun := hM x _ ra t hcall' hargs hacc stackOK_entry
  have hrun2 := V2.eventually_sameMapIn (callStepIn_of_step1C hrun)
  unfold ConLecheX86.Hand.Own.Weak.ParseConclIn
  refine eventually_weaken _ _ _ _ ?_ hrun2
  rintro st ⟨hout, hsm⟩
  obtain ⟨hpc, hret, _hkept, hres'⟩ := hout.resolve_right (fun ⟨hend, _⟩ => hends _ _ hend)
  obtain ⟨hrsp, hdf', hsaved, x1, y1, hu1, hd1, hx1, u1, v1, hu1', hd1', hres1, hsat1⟩ := hret
  obtain ⟨_, ⟨hA, hB, hdAB, rfl, hpA, rfl⟩, hk1⟩ := hsat1
  have hkX := ConLecheX86.Engine.TopHeap.kmatches_right hdAB hk1
  have hkey : ∀ p b, h₁.phys p = some (.rw b) → p ∈ v1 := by
    intro p b hp
    have hv0 : p ∈ v0 := by
      have := hk0 p (.rw b) (by simp [Heap.union_phys, hp])
      exact Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp_all)
    have hy0 : p ∈ y0 := by
      rw [← hu0', Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr hv0
    have hnx0 : ¬ p ∈ x0 := by
      intro hx
      have : p ∈ x0.inter y0 := by
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hx, hy0⟩
      rw [hd0] at this; exact Std.ExtHashMap.not_mem_empty this
    have ht : p ∈ t.dmem := by
      rw [← hu0, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inr hy0
    have hst : p ∈ st.data.dmem := (hsm p).mpr ht
    obtain ⟨bs1, hl1, hx1e⟩ := hx1
    have hnx1 : ¬ p ∈ x1 := by
      intro hx
      rw [← hx1e] at hx
      apply hnx0
      rw [← hx0]
      exact mem_At_len (by rw [hl1, Int.toBytes_length]) hx
    have hy1 : p ∈ y1 := by
      rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hst
      exact hst.resolve_left hnx1
    obtain ⟨bsr, hlr, hu1e⟩ := hres1
    rw [← hu1', Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hy1
    rcases hy1 with hu | hv
    · rw [← hu1e] at hu; exact absurd hu (not_mem_At_nil hlr)
    · exact hv
  let g : BitVec 64 → BitVec 8 := fun p => ((v1.get? p).getD 0).toBitVec
  have hrw : ∀ p b, h₁.phys p = some (.rw b) → v1.get? p = some (UInt8.ofBitVec (g p)) := by
    intro p b hp
    have hm := hkey p b hp
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_some_getElem hm]
    simp [g, Std.ExtHashMap.getElem?_eq_some_getElem hm]
  have hkR := ConLecheX86.Engine.TopHeap.kmatches_refresh hkX hrw
  have hpost : (callPostParse code ro k0 k1 a (workOf a g)).holds (refresh h₁ g) :=
    callPostParse_of_callPre g hpre1
  refine ⟨hpc, ⟨workOf a g, workOf_length a g,
      ⟨hrsp, hdf', hsaved, x1, y1, hu1, hd1, hx1, u1, v1, hu1', hd1', hres1,
        ⟨_, ⟨refresh h₁ g, h₂, ConLecheX86.Engine.TopHeap.disjoint_refresh_left g hd12, rfl, hpost, hR2⟩, hkR⟩⟩,
      fun h4 => hP st.data v1 (workOf a g) (workOf_length a g) h4
        ⟨_, ⟨hA, _, hdAB, rfl, hpA, trivial⟩, hk1⟩
        ⟨_, ⟨refresh h₁ g, h₂, ConLecheX86.Engine.TopHeap.disjoint_refresh_left g hd12, rfl, hpost, trivial⟩,
          hkR⟩⟩,
    hsm, hres st.data hres'⟩

theorem parseStep_of_goal {P : CallArgs → List (BitVec 8) → Prop}
    (J : CallArgs → MachineData → CallArgs → SepProp)
    (h1 : ∀ (a : CallArgs) (t : MachineData),
      @ConLecheX86.F2.Entries.GoalParse (xhostOf code ro k0 k1 a t) code ro k0 k1 (J a t))
    (h2 : ∀ (a : CallArgs) (t : MachineData) (m : Mem 64) (w : List (BitVec 8)),
      (J a t a ∗ anyHeap).Satisfies m → ConLecheX86.F2.Entries.WorkBytes m a w →
      (pointsToBytesRO a.pins (bytesOf a.pb) ∗ textImage code ro k0 k1 ∗ anyHeap).Satisfies m → P a w) :
    ConLecheX86.Hand.Own.Weak.ParseStepAtW @ConLecheX86.Hand.Own.PinCells.CallInE (ConLecheX86.Hand.Own.Weak.ParseConclIn P code ro) code ro k0 k1 := by
  intro a Rf ra t hcall hin hap
  have h0 : ConLecheX86.Check.STACK_ROOM = 0 := rfl
  have hacc : (@ConLecheX86.F2.Entries.clParseC (xhostOf code ro k0 k1 a t) code ro k0 k1 (J a t)).acc a
      t.noMem := by
    refine ⟨fun j hj => Or.inr (Or.inl ⟨j, hj, rfl⟩), fun j hj => Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)),
      fun j hj => Or.inl (Or.inl ⟨j, hj, rfl⟩), fun j hj => Or.inl ⟨j, hj, rfl⟩,
      fun j hj => Or.inl (Or.inr ⟨j, by rw [h0]; lia, by simp [h0]⟩),
      fun j hj => Or.inr ⟨j, by rw [h0]; lia, by simp [h0]⟩,
      fun x hx => Or.inr (Or.inr (Or.inr hx))⟩
  refine parseConcl_of_meets (x := a) (h1 a t) rfl ⟨hin, hap⟩ hacc (fun _ _ h => h) (fun _ h => h) ?_ hcall
  intro s m w hw h4 hs1 hs2
  have e : (@ConLecheX86.F2.Entries.clParseC (xhostOf code ro k0 k1 a t) code ro k0 k1 (J a t)).post a t.noMem
      s.noMem = J a t a ∗ anyHeap := if_pos h4
  rw [e] at hs1
  have hs1' : m ⊨ J a t a ∗ anyHeap := by
    refine Satisfies.mono ?_ hs1
    rw [sepConj_assoc]
    exact sepConj_mono_right (fun _ _ => trivial)
  exact h2 a t m w hs1' (workBytes_of_sat hw hs2) (pinsImage_of_sat hs2)

end Link

open ConLecheX86.F2.Compose.C (PartsF2)
open ConLecheX86.F2.Entries (InvOfH)

end ConLecheX86.F2.Compose.LinkB
