import X86Arm.Fill

/-!
# The heap of a program's data

The release's theorem about the start code asks for a heap of the assertion `textImage`. `image_heap` makes one from a
memory that holds the data of the program.
-/

namespace X86Arm

open Kraken (Directive Program Layout WellFormedLayout Sized Label Labels label!)
open Kraken.X64 (Host)
open X86WP.Heap ConLecheX86.Check

section
variable [H : Host]

/-- Every cell of `h` is a byte of the data of a directive from `lo` up to `hi`. -/
def CellsOf (lo hi : Nat) (h : Heap) : Prop :=
  (∀ x, h.mapped x = false) ∧ ∀ x c, h.phys x = some c → ∃ (k : Nat) (d : XDir) (n : Nat), lo ≤ k ∧ k < hi ∧
    Host.prog[k]? = some d ∧ n < (ConLecheX86.Check.dirImage d (Host.addrOf k)).length ∧
      x = (Host.addrOf k).toBitVec + .ofNat 64 n

theorem dirImage_size {k : Nat} {d : XDir} (hd : Host.prog[k]? = some d) (a : Int64) :
    (ConLecheX86.Check.dirImage d a).length ≤ Host.layout.size k := by
  unfold Layout.size
  rw [hd]
  cases d with
  | byteArray c =>
    show (c.data.toList.map _).length ≤ c.size
    rw [List.length_map, Array.length_toList]; exact Nat.le_refl _
  | word n e =>
    show ((Int.toBytes n _).map _).length ≤ n
    rw [List.length_map, Int.toBytes_length]; exact Nat.le_refl _
  | _ => exact Nat.zero_le _

theorem addr_nat (k n : Nat) : (Host.addrOf k).toBitVec + .ofNat 64 n =
    Host.exe.startAddr.toBitVec + .ofNat 64 (Host.exe.sizeBefore k + n) := by
  show (_ + Int64.ofNat _).toBitVec + _ = _
  rw [Int64.toBitVec_add, Int64.toBitVec_ofNat', BitVec.ofNat_add, BitVec.add_assoc]

theorem CellsOf.disjoint {a b c e : Nat} {h1 h2 : Heap} (i1 : CellsOf a b h1) (i2 : CellsOf c e h2) (hbc : b ≤ c) :
    h1.Disjoint h2 := by
  refine ⟨fun x => ?_, fun x => .inl (i1.1 x)⟩
  cases e1 : h1.phys x with
  | none => exact Heap.CellDisjoint.none_left _
  | some u =>
    cases e2 : h2.phys x with
    | none => exact Heap.CellDisjoint.none_right _
    | some v =>
      obtain ⟨k, d, n, _, k2, k3, k4, rfl⟩ := i1.2 x u e1
      obtain ⟨k', d', n', k1', _, k3', k4', e⟩ := i2.2 _ v e2
      exfalso
      rw [addr_nat, addr_nat] at e
      have s1 := size_eq Host.prog k3
      have s2 := size_eq Host.prog k3'
      have l1 := dirImage_size k3 (Host.addrOf k)
      have l2 := dirImage_size k3' (Host.addrOf k')
      have m1 : Host.exe.sizeBefore (k + 1) ≤ Host.exe.sizeBefore k' := Kraken.Executable.sizeBefore_mono _ (by omega)
      have t := Program.sizeBefore_lt Host.prog (k' + 1)
      have s1 : Host.exe.sizeBefore (k + 1) = Host.exe.sizeBefore k + Host.layout.size k := s1
      have s2 : Host.exe.sizeBefore (k' + 1) = Host.exe.sizeBefore k' + Host.layout.size k' := s2
      have t : Host.exe.sizeBefore (k' + 1) < 2 ^ 64 := t
      have e := congrArg (fun z => (z - Host.exe.startAddr.toBitVec).toNat) e
      simp only [BitVec.add_comm Host.exe.startAddr.toBitVec, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at e
      omega

theorem CellsOf.mono {a b c e : Nat} {h : Heap} (i : CellsOf a b h) (h1 : c ≤ a) (h2 : b ≤ e) : CellsOf c e h :=
  ⟨i.1, fun x u hu => by
    obtain ⟨k, d, n, k1, k2, k3⟩ := i.2 x u hu
    exact ⟨k, d, n, by omega, by omega, k3⟩⟩

theorem CellsOf.union {a b : Nat} {h1 h2 : Heap} (i1 : CellsOf a b h1) (i2 : CellsOf a b h2) :
    CellsOf a b (h1.union h2) := by
  refine ⟨fun x => ?_, fun x c hc => ?_⟩
  · show (h1.mapped x || h2.mapped x) = false
    rw [i1.1, i2.1]; rfl
  · have hc : (h1.phys x).or (h2.phys x) = some c := hc
    cases e : h1.phys x with
    | some u => exact i1.2 x u e
    | none => rw [e] at hc; exact i2.2 x c hc

omit H in
theorem kmatches_union {h1 h2 : Heap} {m : DataMem} (k1 : h1.KMatches m) (k2 : h2.KMatches m) :
    (h1.union h2).KMatches m := by
  intro x c hc
  have hc : (h1.phys x).or (h2.phys x) = some c := hc
  cases e : h1.phys x with
  | some u => rw [e] at hc; cases hc; exact k1 x c e
  | none => rw [e] at hc; exact k2 x c hc

/-- The bytes `bs` are in the memory `m` at `a`. -/
def BytesAt (m : DataMem) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (b : BitVec 8), bs[j]? = some b → m[a + .ofNat 64 j]? = some (.ofBitVec b)

/-- **The heap of the data of the directives `ds`**, which lie in the program from `K + i` on. -/
theorem image_heap {m : DataMem} (K : Nat) : ∀ (ds : XProg) (i : Nat),
    (∀ (j : Nat) (d : XDir), ds[j]? = some d → Host.prog[K + i + j]? = some d ∧
      BytesAt m (Host.addrOf (K + i + j)).toBitVec (ConLecheX86.Check.dirImage d (Host.addrOf (K + i + j)))) →
    ∃ h, (ConLecheX86.Check.imageFrom (fun i => Host.addrOf (K + i)) ds i).holds h ∧
      CellsOf (K + i) (K + i + ds.length) h ∧ h.KMatches m
  | [], i, _ => ⟨Heap.empty, rfl, ⟨fun _ => rfl, fun _ _ h => (nomatch h)⟩, fun _ _ h => (nomatch h)⟩
  | d :: ds, i, hds => by
    obtain ⟨h2, p2, c2, k2⟩ := image_heap K ds (i + 1) fun j d' hj => by
      have := hds (j + 1) d' hj
      rw [show K + (i + 1) + j = K + i + (j + 1) by omega]; exact this
    obtain ⟨g1, g2⟩ := hds 0 d rfl
    rw [Nat.add_zero] at g1 g2
    have hl : (ConLecheX86.Check.dirImage d (Host.addrOf (K + i))).length ≤ 2 ^ 64 := by
      have a1 := dirImage_size g1 (Host.addrOf (K + i))
      have a2 : Host.exe.sizeBefore (K + i + 1) = Host.exe.sizeBefore (K + i) + Host.layout.size (K + i) :=
        size_eq Host.prog g1
      have a3 : Host.exe.sizeBefore (K + i + 1) < 2 ^ 64 := Program.sizeBefore_lt Host.prog (K + i + 1)
      omega
    have ph : ∀ x c, (Heap.bytesK .ro (Host.addrOf (K + i)).toBitVec
        (ConLecheX86.Check.dirImage d (Host.addrOf (K + i)))).phys x = some c →
        ∃ hx : (x - (Host.addrOf (K + i)).toBitVec).toNat < (ConLecheX86.Check.dirImage d (Host.addrOf (K + i))).length,
          c = .ro (ConLecheX86.Check.dirImage d (Host.addrOf (K + i)))[(x - (Host.addrOf (K + i)).toBitVec).toNat] := by
      intro x c hc
      simp only [Heap.bytesK] at hc
      split at hc
      · rename_i hx; exact ⟨hx, (Option.some.inj hc).symm⟩
      · cases hc
    have ad : ∀ x a : BitVec 64, x = a + BitVec.ofNat 64 (x - a).toNat := by
      intro x a; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have c1 : CellsOf (K + i) (K + i + 1) (Heap.bytesK .ro (Host.addrOf (K + i)).toBitVec
        (ConLecheX86.Check.dirImage d (Host.addrOf (K + i)))) := by
      refine ⟨fun _ => rfl, fun x c hc => ?_⟩
      obtain ⟨hx, _⟩ := ph x c hc
      exact ⟨K + i, d, _, Nat.le_refl _, by omega, g1, hx, ad _ _⟩
    refine ⟨_, ⟨_, h2, c1.disjoint c2 (by omega), rfl, (pointsToBytesRO_holds hl).mpr rfl, p2⟩, ?_, ?_⟩
    · exact (c1.mono (Nat.le_refl _) (by simp only [List.length_cons]; omega)).union
        (c2.mono (by omega) (by simp only [List.length_cons]; omega))
    · refine kmatches_union (fun x c hc => ?_) k2
      obtain ⟨hx, rfl⟩ := ph x c hc
      have := g2 _ _ (List.getElem?_eq_getElem hx)
      rw [← ad] at this
      exact this

end

end X86Arm
