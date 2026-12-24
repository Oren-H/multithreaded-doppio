namespace ConLecheX86.Hand.Prove.F0.IdmapLayout

/-- The entries of each id map when the small map's arena has `C_IDMAP_BIG_MIN` units or more. -/
def C_IDMAP_BIG : Nat := 536870912

/-- The least arena units of the small map with which its id maps have `C_IDMAP_BIG` entries. -/
def C_IDMAP_BIG_MIN : Nat := 2936012800

/-- The bound on the parse's room (4-byte units, 4,800 MiB) when the small map's arena is not whole. -/
def C_PARSE_ROOM_SM : Nat := 1258291200

end ConLecheX86.Hand.Prove.F0.IdmapLayout
