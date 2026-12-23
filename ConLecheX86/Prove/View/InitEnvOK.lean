import ConLecheX86.Prove.View.InitWhole
import ConLecheX86.M6.BuiltinLink
import ConLecheX86.M4a.NamesLink

open Kraken.X64

open ConLeche ConLecheX86.Model ConLecheX86.Prove.Store ConLecheX86.Prove.Env ConLecheX86.Prove.F7
open ConLecheX86.Link (wkN_mem_all natOpNamesH_iff natDivModNamesH_iff byteOpNamesH_iff ofListGateNamesH_iff wkN_natOpNames_name
  wkN_natDivModNames_name wkN_byteOpNames_name wkN_ofListGateNames_name nameIs_iff)

namespace ConLecheX86.Prove.View.InitEnv

/-! ## The empty view finds nothing -/

theorem findV_empty {st : Store} {wk : Wk} (n : Handle) : (EnvV.ofT EnvT.empty wk).findV st n = none := by
  unfold EnvV.findV EnvV.ofT EnvT.findH
  simp only [List.find?_nil]
  split <;> simp [EnvT.empty]

theorem findTableV_empty {st : Store} {wk : Wk} (T : Handle) : (EnvV.ofT EnvT.empty wk).findTableV st T = none := by
  unfold EnvV.findTableV
  rw [findV_empty]
  rfl

/-! ## A handle that decodes as a name is a name node -/

/-! ## The flag byte of a name, from M6's `wkFlag` -/

/-- **A property of the flag byte of a con-leche name**, from the property at every well-known name: the flag byte is
the flag of the first well-known name that is it (`flagOf`), else 0. -/
theorem flagOf_prop (P : Nat → Prop) (L : List WkN)
    (hk : ∀ k : WkN, (P (ConLecheX86.Model.Builtin.wkFlag k).toNat ↔ L.contains k = true))
    (hn : ∀ k : WkN, (L.contains k = true ↔ (L.map WkN.name).contains k.name = true))
    (h0 : ¬ P 0) (N : Name) :
    (P (ConLecheX86.Link.flagOf N).toNat ↔ (L.map WkN.name).contains N = true) := by
  unfold ConLecheX86.Link.flagOf
  split
  · rename_i k hk'
    have hkn : (k.name == N) = true := List.find?_some (p := fun k : WkN => k.name == N) hk'
    have e : N = k.name := (beq_iff_eq.mp hkn).symm
    subst e
    exact (hk k).trans (hn k)
  · rename_i hk'
    have hz : ¬ ((L.map WkN.name).contains N = true) := by
      rw [List.contains_iff_mem]
      intro hm
      obtain ⟨k', _, hkk⟩ := List.mem_map.mp hm
      exact List.find?_eq_none.mp hk' k' (wkN_mem_all k') (beq_iff_eq.mpr hkk)
    exact iff_of_false h0 hz

theorem natOp_flag (k : WkN) :
    ((8 ≤ (ConLecheX86.Model.Builtin.wkFlag k).toNat % 32 ∧ (ConLecheX86.Model.Builtin.wkFlag k).toNat % 32 < 15) ↔
      WkN.natOpNames.contains k = true) := by
  cases k <;> decide

theorem natOp_name (k : WkN) :
    (WkN.natOpNames.contains k = true ↔ (WkN.natOpNames.map WkN.name).contains k.name = true) := by
  cases k <;> decide

theorem natDivMod_flag (k : WkN) :
    ((15 ≤ (ConLecheX86.Model.Builtin.wkFlag k).toNat % 32 ∧ (ConLecheX86.Model.Builtin.wkFlag k).toNat % 32 < 23) ↔
      WkN.natDivModNames.contains k = true) := by
  cases k <;> decide

theorem natDivMod_name (k : WkN) :
    (WkN.natDivModNames.contains k = true ↔ (WkN.natDivModNames.map WkN.name).contains k.name = true) := by
  cases k <;> decide

theorem byteOp_flag (k : WkN) :
    ((23 ≤ (ConLecheX86.Model.Builtin.wkFlag k).toNat % 32 ∧ (ConLecheX86.Model.Builtin.wkFlag k).toNat % 32 < 26) ↔
      WkN.byteOpNames.contains k = true) := by
  cases k <;> decide

theorem byteOp_name (k : WkN) :
    (WkN.byteOpNames.contains k = true ↔ (WkN.byteOpNames.map WkN.name).contains k.name = true) := by
  cases k <;> decide

theorem ofListGate_flag (k : WkN) :
    (26 ≤ (ConLecheX86.Model.Builtin.wkFlag k).toNat % 32 ↔ WkN.ofListGateNames.contains k = true) := by
  cases k <;> decide

theorem ofListGate_name (k : WkN) :
    (WkN.ofListGateNames.contains k = true ↔ (WkN.ofListGateNames.map WkN.name).contains k.name = true) := by
  cases k <;> decide

theorem byteSize_flag (k : WkN) :
    ((ConLecheX86.Model.Builtin.wkFlag k).toNat % 32 = 23 ↔ [WkN.byteArraySizeName].contains k = true) := by
  cases k <;> decide

theorem byteSize_name (k : WkN) :
    ([WkN.byteArraySizeName].contains k = true ↔ ([WkN.byteArraySizeName].map WkN.name).contains k.name = true) := by
  cases k <;> decide

theorem byteGet_flag (k : WkN) :
    ((ConLecheX86.Model.Builtin.wkFlag k).toNat % 32 = 24 ↔ [WkN.byteArrayGetAsNatName].contains k = true) := by
  cases k <;> decide

theorem byteGet_name (k : WkN) :
    ([WkN.byteArrayGetAsNatName].contains k = true ↔
      ([WkN.byteArrayGetAsNatName].map WkN.name).contains k.name = true) := by
  cases k <;> decide

/-- Membership in a list of one name. -/
theorem contains_one (k : WkN) (N : Name) : ([k].map WkN.name).contains N = (N == k.name) := by
  rw [List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false]

/-- The flag number of a flag word `flagOf n * 2 ^ 32` is the flag byte's low five bits. -/
theorem flagNumW_flagWord (f : Nat) (_hf : f < 256) : flagNumW (BitVec.ofNat 64 (f * 2 ^ 32)) = f % 32 := by
  unfold flagNumW
  rw [BitVec.toNat_ofNat]
  omega

/-! ## The operation of a name, from M6's `wkFlag` -/

/-- `natBinOpOfH?` on the decoded name (the same test order). -/
def natOpOfName (N : Name) : Option ConLeche.Cached.NatBinOp :=
  if N == WkN.natAddName.name then some .add
  else if N == WkN.natSubName.name then some .sub
  else if N == WkN.natMulName.name then some .mul
  else if N == WkN.natPowName.name then some .pow
  else if N == WkN.natBeqName.name then some .beq
  else if N == WkN.natBleName.name then some .ble
  else if N == WkN.natDivName.name then some .div
  else if N == WkN.natModName.name then some .mod
  else if N == WkN.natGcdName.name then some .gcd
  else if N == WkN.natLandName.name then some .land
  else if N == WkN.natLorName.name then some .lor
  else if N == WkN.natXorName.name then some .xor
  else if N == WkN.natShiftLeftName.name then some .shiftLeft
  else if N == WkN.natShiftRightName.name then some .shiftRight
  else none

/-- The operation a flag number names (`9 + op.ctorIdx`, M6's `wkFlag`). -/
def natOpOfR (r : Nat) : Option ConLeche.Cached.NatBinOp :=
  if r = 9 then some .add else if r = 10 then some .sub else if r = 11 then some .mul
  else if r = 12 then some .pow else if r = 13 then some .beq else if r = 14 then some .ble
  else if r = 15 then some .div else if r = 16 then some .mod else if r = 17 then some .gcd
  else if r = 18 then some .land else if r = 19 then some .lor else if r = 20 then some .xor
  else if r = 21 then some .shiftLeft else if r = 22 then some .shiftRight else none

/-- The operation of a constructor index (a left inverse of `ctorIdx`). -/
private def opOfIdx : Nat → ConLeche.Cached.NatBinOp
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .pow | 4 => .beq | 5 => .ble | 6 => .div
  | 7 => .mod | 8 => .gcd | 9 => .land | 10 => .lor | 11 => .xor | 12 => .shiftLeft | _ => .shiftRight

private theorem opOfIdx_ctorIdx (op : ConLeche.Cached.NatBinOp) : opOfIdx op.ctorIdx = op := by
  cases op <;> rfl

/-- `NatBinOp` derives no `DecidableEq`; this file's own, by the constructor index. -/
private instance decEqNatBinOp : DecidableEq ConLeche.Cached.NatBinOp := fun a b =>
  decidable_of_iff (a.ctorIdx = b.ctorIdx)
    ⟨fun h => (opOfIdx_ctorIdx a).symm.trans ((congrArg opOfIdx h).trans (opOfIdx_ctorIdx b)),
     fun h => h ▸ rfl⟩

theorem natOpOfR_iff (op : ConLeche.Cached.NatBinOp) : ∀ r, r < 32 → (natOpOfR r = some op ↔ r = op.ctorIdx + 9) := by
  cases op <;> decide

theorem natOpOfName_wk (k : WkN) :
    natOpOfName k.name = natOpOfR ((ConLecheX86.Model.Builtin.wkFlag k).toNat % 32) := by
  cases k <;> first | decide | rfl

theorem natBinOpOfH?_name {st : Store} {fe : EnvV} {c : Handle} {N : Name} (hwf : st.WF) (hwk : WkOK st fe.wk)
    (hd : st.decodeN c = some N) : ConLecheX86.Model.M3c.natBinOpOfH? fe c = natOpOfName N := by
  unfold ConLecheX86.Model.M3c.natBinOpOfH? natOpOfName
  simp only [ConLecheX86.Model.M3c.wkIs, nameIs_iff hwf hwk hd]

/-- **The operation of a con-leche name is the one its flag byte names.** -/
theorem flagOf_op (N : Name) (op : ConLeche.Cached.NatBinOp) :
    (natOpOfName N = some op ↔ (ConLecheX86.Link.flagOf N).toNat % 32 = op.ctorIdx + 9) := by
  unfold ConLecheX86.Link.flagOf
  split
  · rename_i k hk'
    have hkn : (k.name == N) = true := List.find?_some (p := fun k : WkN => k.name == N) hk'
    have e : N = k.name := (beq_iff_eq.mp hkn).symm
    subst e
    rw [natOpOfName_wk k]
    exact natOpOfR_iff op _ (Nat.mod_lt _ (by decide))
  · rename_i hk'
    have hne : ∀ k : WkN, (N == k.name) = false := fun k => by
      rw [Bool.eq_false_iff]
      intro hb
      exact List.find?_eq_none.mp hk' k (wkN_mem_all k) (beq_iff_eq.mpr (beq_iff_eq.mp hb).symm)
    have hnone : natOpOfName N = none := by simp [natOpOfName, hne]
    rw [hnone]
    exact iff_of_false (by simp) (by show ¬ (0 = op.ctorIdx + 9); omega)

/-! ## The theorem -/

/-- The name word (the low half of word 2) of a flag word is 0. -/
theorem fld_flagWord (f : Nat) (_hf : f < 256) : fld (BitVec.ofNat 64 (f * 2 ^ 32)) 0 32 = 0 := by
  unfold fld
  rw [BitVec.toNat_ofNat]
  omega

end ConLecheX86.Prove.View.InitEnv

namespace ConLecheX86.Prove.View

end ConLecheX86.Prove.View
