// Unbounded Dafny proofs of the Cordis paper metatheorems (arXiv:2608.25512 §3-§4)
// directly over the executable TypeScript kernel `src/kernel.ts` (0 assumes, 0 axioms).

include "src/kernel.dfy"

// =========================================================================
// 1. Paper §3.1 & §3.4.2 — Witnessed Tagged-Table Coeffect (Def 8, Thm 43, Def 46)
// =========================================================================

lemma Lemma_TableHasTagConcat(a: seq<TaggedEntry>, b: seq<TaggedEntry>, tag: int)
  ensures tableHasTag(a + b, tag) <==> (tableHasTag(a, tag) || tableHasTag(b, tag))
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    Lemma_TableHasTagConcat(a[1..], b, tag);
  }
}

lemma Lemma_TableRemoveMissing(entries: seq<TaggedEntry>, tag: int)
  requires !tableHasTag(entries, tag)
  ensures tableRemove(entries, tag) == entries
  decreases |entries|
{
  if |entries| > 0 {
    Lemma_TableRemoveMissing(entries[1..], tag);
  }
}

lemma Lemma_TableRemoveConcat(a: seq<TaggedEntry>, b: seq<TaggedEntry>, tag: int)
  ensures tableRemove(a + b, tag) == tableRemove(a, tag) + tableRemove(b, tag)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    Lemma_TableRemoveConcat(a[1..], b, tag);
  }
}

/** Paper Def 8 (Witnessed Revertibility): removing a freshly inserted tag restores the exact table. */
lemma Theorem_TableInsertThenRemoveExact(entries: seq<TaggedEntry>, tag: int, val: int)
  requires !tableHasTag(entries, tag)
  ensures tableRemove(tableInsert(entries, tag, val), tag) == entries
{
  var inserted := entries + [TaggedEntry(tag, val)];
  Lemma_TableRemoveConcat(entries, [TaggedEntry(tag, val)], tag);
  Lemma_TableRemoveMissing(entries, tag);
  assert tableRemove([TaggedEntry(tag, val)], tag) == [];
}

lemma Lemma_TableRemoveEliminates(entries: seq<TaggedEntry>, tag: int)
  ensures !tableHasTag(tableRemove(entries, tag), tag)
  decreases |entries|
{
  if |entries| > 0 {
    Lemma_TableRemoveEliminates(entries[1..], tag);
  }
}

lemma Lemma_TableHasTagAfterRemoveOther(entries: seq<TaggedEntry>, rmTag: int, qTag: int)
  requires rmTag != qTag
  ensures tableHasTag(tableRemove(entries, rmTag), qTag) == tableHasTag(entries, qTag)
  decreases |entries|
{
  if |entries| > 0 {
    Lemma_TableHasTagAfterRemoveOther(entries[1..], rmTag, qTag);
  }
}

lemma Lemma_TableLookupConcat(a: seq<TaggedEntry>, b: seq<TaggedEntry>, tag: int)
  ensures tableLookup(a + b, tag) == (if tableHasTag(a, tag) then tableLookup(a, tag) else tableLookup(b, tag))
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    Lemma_TableLookupConcat(a[1..], b, tag);
  }
}

lemma Lemma_TableLookupAfterRemoveOther(entries: seq<TaggedEntry>, rmTag: int, qTag: int)
  requires rmTag != qTag
  ensures tableLookup(tableRemove(entries, rmTag), qTag) == tableLookup(entries, qTag)
  decreases |entries|
{
  if |entries| > 0 {
    Lemma_TableLookupAfterRemoveOther(entries[1..], rmTag, qTag);
  }
}

/** Observational equivalence `≃_table` induced by `tableHasTag` and `tableLookup` (Paper Def 31). */
ghost predicate TableObsEquiv(a: seq<TaggedEntry>, b: seq<TaggedEntry>)
{
  (forall t: int :: tableHasTag(a, t) == tableHasTag(b, t)) &&
  (forall t: int :: tableLookup(a, t) == tableLookup(b, t))
}

/** Paper Def 46 (Forward-Forward Commutativity up to `≃_table`): distinct-tag inserts commute. */
lemma Theorem_TableInsertInsertCommute(
  entries: seq<TaggedEntry>,
  t1: int, v1: int,
  t2: int, v2: int
)
  requires t1 != t2
  requires !tableHasTag(entries, t1) && !tableHasTag(entries, t2)
  ensures !tableHasTag(tableInsert(entries, t1, v1), t2)
  ensures !tableHasTag(tableInsert(entries, t2, v2), t1)
  ensures TableObsEquiv(
    tableInsert(tableInsert(entries, t1, v1), t2, v2),
    tableInsert(tableInsert(entries, t2, v2), t1, v1)
  )
{
  var ab1 := tableInsert(entries, t1, v1);
  var ba1 := tableInsert(entries, t2, v2);
  Lemma_TableHasTagConcat(entries, [TaggedEntry(t1, v1)], t2);
  Lemma_TableHasTagConcat(entries, [TaggedEntry(t2, v2)], t1);
  var ab := tableInsert(ab1, t2, v2);
  var ba := tableInsert(ba1, t1, v1);

  forall t: int
    ensures tableHasTag(ab, t) == tableHasTag(ba, t)
    ensures tableLookup(ab, t) == tableLookup(ba, t)
  {
    Lemma_TableHasTagConcat(entries, [TaggedEntry(t1, v1)], t);
    Lemma_TableHasTagConcat(ab1, [TaggedEntry(t2, v2)], t);
    Lemma_TableHasTagConcat(entries, [TaggedEntry(t2, v2)], t);
    Lemma_TableHasTagConcat(ba1, [TaggedEntry(t1, v1)], t);

    Lemma_TableLookupConcat(entries, [TaggedEntry(t1, v1)], t);
    Lemma_TableLookupConcat(ab1, [TaggedEntry(t2, v2)], t);
    Lemma_TableLookupConcat(entries, [TaggedEntry(t2, v2)], t);
    Lemma_TableLookupConcat(ba1, [TaggedEntry(t1, v1)], t);
  }
}

/** Paper Def 46 (Forward-Inverse Commutation): distinct-tag insert and remove commute identically. */
lemma Theorem_TableInsertRemoveCommute(
  entries: seq<TaggedEntry>,
  insTag: int, val: int,
  rmTag: int
)
  requires insTag != rmTag
  requires !tableHasTag(entries, insTag)
  ensures !tableHasTag(tableRemove(entries, rmTag), insTag)
  ensures tableRemove(tableInsert(entries, insTag, val), rmTag) ==
          tableInsert(tableRemove(entries, rmTag), insTag, val)
{
  Lemma_TableHasTagAfterRemoveOther(entries, rmTag, insTag);
  Lemma_TableRemoveConcat(entries, [TaggedEntry(insTag, val)], rmTag);
  assert tableRemove([TaggedEntry(insTag, val)], rmTag) == [TaggedEntry(insTag, val)];
}

/** Paper Def 46 (Inverse-Inverse Commutation): any two removals commute identically. */
lemma Theorem_TableRemoveRemoveCommute(entries: seq<TaggedEntry>, t1: int, t2: int)
  ensures tableRemove(tableRemove(entries, t1), t2) == tableRemove(tableRemove(entries, t2), t1)
  decreases |entries|
{
  if |entries| > 0 {
    Theorem_TableRemoveRemoveCommute(entries[1..], t1, t2);
  }
}

/** Paper Thm 43 (Out-of-order / Permutation-Invariant Recovery): reverting `t1` then `t2` or `t2` then `t1` both recover `entries` identically. */
lemma Theorem_TablePermutationRecovery(
  entries: seq<TaggedEntry>,
  t1: int, v1: int,
  t2: int, v2: int
)
  requires t1 != t2
  requires !tableHasTag(entries, t1) && !tableHasTag(entries, t2)
  ensures !tableHasTag(tableInsert(entries, t1, v1), t2)
  ensures tableRemove(tableRemove(tableInsert(tableInsert(entries, t1, v1), t2, v2), t2), t1) == entries
  ensures tableRemove(tableRemove(tableInsert(tableInsert(entries, t1, v1), t2, v2), t1), t2) == entries
{
  Lemma_TableHasTagConcat(entries, [TaggedEntry(t1, v1)], t2);
  var s1 := tableInsert(entries, t1, v1);
  var s2 := tableInsert(s1, t2, v2);
  Theorem_TableInsertThenRemoveExact(s1, t2, v2);
  Theorem_TableInsertThenRemoveExact(entries, t1, v1);
  Theorem_TableRemoveRemoveCommute(s2, t1, t2);
}

// =========================================================================
// 2. Helper Lemmas on Kernel Lists & Registry Predicates
// =========================================================================

lemma Lemma_HasScopedKeySpec(sks: seq<ScopedKey>, key: string, realm: int)
  ensures hasScopedKey(sks, key, realm) <==>
          (exists i :: 0 <= i < |sks| && sks[i].key == key && sks[i].realm == realm)
  decreases |sks|
{
  if |sks| > 0 {
    Lemma_HasScopedKeySpec(sks[1..], key, realm);
    if exists i :: 0 <= i < |sks| && sks[i].key == key && sks[i].realm == realm {
      var i :| 0 <= i < |sks| && sks[i].key == key && sks[i].realm == realm;
      if i > 0 {
        assert sks[1..][i - 1] == sks[i];
      }
    }
    if hasScopedKey(sks[1..], key, realm) {
      var j :| 0 <= j < |sks[1..]| && sks[1..][j].key == key && sks[1..][j].realm == realm;
      assert sks[j + 1] == sks[1..][j];
    }
  }
}

lemma Lemma_ScopedKeysDisjointSpec(a: seq<ScopedKey>, b: seq<ScopedKey>)
  ensures scopedKeysDisjoint(a, b) <==>
          (forall i, j :: 0 <= i < |a| && 0 <= j < |b| ==> !(a[i].key == b[j].key && a[i].realm == b[j].realm))
  decreases |a|
{
  if |a| > 0 {
    Lemma_HasScopedKeySpec(b, a[0].key, a[0].realm);
    Lemma_ScopedKeysDisjointSpec(a[1..], b);
    if !scopedKeysDisjoint(a, b) {
      if hasScopedKey(b, a[0].key, a[0].realm) {
        var j :| 0 <= j < |b| && b[j].key == a[0].key && b[j].realm == a[0].realm;
        assert a[0].key == b[j].key && a[0].realm == b[j].realm;
      } else {
        var i, j :| 0 <= i < |a[1..]| && 0 <= j < |b| && a[1..][i].key == b[j].key && a[1..][i].realm == b[j].realm;
        assert a[i + 1] == a[1..][i];
      }
    }
  }
}

lemma Lemma_HasFiberSpec(fibers: seq<FiberRecord>, id: int)
  ensures hasFiber(fibers, id) <==> (exists i :: 0 <= i < |fibers| && fibers[i].id == id)
  decreases |fibers|
{
  if |fibers| > 0 {
    Lemma_HasFiberSpec(fibers[1..], id);
    if exists i :: 0 <= i < |fibers| && fibers[i].id == id {
      var i :| 0 <= i < |fibers| && fibers[i].id == id;
      if i > 0 { assert fibers[1..][i - 1] == fibers[i]; }
    }
    if hasFiber(fibers[1..], id) {
      var j :| 0 <= j < |fibers[1..]| && fibers[1..][j].id == id;
      assert fibers[j + 1] == fibers[1..][j];
    }
  }
}

lemma Lemma_HasChildFiberSpec(fibers: seq<FiberRecord>, parentId: int)
  ensures hasChildFiber(fibers, parentId) <==> (exists i :: 0 <= i < |fibers| && fibers[i].parentId == parentId)
  decreases |fibers|
{
  if |fibers| > 0 {
    Lemma_HasChildFiberSpec(fibers[1..], parentId);
    if exists i :: 0 <= i < |fibers| && fibers[i].parentId == parentId {
      var i :| 0 <= i < |fibers| && fibers[i].parentId == parentId;
      if i > 0 { assert fibers[1..][i - 1] == fibers[i]; }
    }
    if hasChildFiber(fibers[1..], parentId) {
      var j :| 0 <= j < |fibers[1..]| && fibers[1..][j].parentId == parentId;
      assert fibers[j + 1] == fibers[1..][j];
    }
  }
}

lemma Lemma_ViewNamesProviderSpec(view: seq<ViewEntry>, providerId: int)
  ensures viewNamesProvider(view, providerId) <==> (exists i :: 0 <= i < |view| && view[i].providerId == providerId)
  decreases |view|
{
  if |view| > 0 {
    Lemma_ViewNamesProviderSpec(view[1..], providerId);
    if exists i :: 0 <= i < |view| && view[i].providerId == providerId {
      var i :| 0 <= i < |view| && view[i].providerId == providerId;
      if i > 0 { assert view[1..][i - 1] == view[i]; }
    }
    if viewNamesProvider(view[1..], providerId) {
      var j :| 0 <= j < |view[1..]| && view[1..][j].providerId == providerId;
      assert view[j + 1] == view[1..][j];
    }
  }
}

lemma Lemma_IsReliedUponSpec(fibers: seq<FiberRecord>, providerId: int)
  ensures isReliedUpon(fibers, providerId) <==>
          (exists i, j ::
            0 <= i < |fibers| &&
            fibers[i].id != providerId &&
            isInstalledPhase(fibers[i].phase) &&
            0 <= j < |fibers[i].committed| &&
            fibers[i].committed[j].providerId == providerId)
  decreases |fibers|
{
  if |fibers| > 0 {
    Lemma_ViewNamesProviderSpec(fibers[0].committed, providerId);
    Lemma_IsReliedUponSpec(fibers[1..], providerId);
    if isReliedUpon(fibers[1..], providerId) {
      var i, j :|
        0 <= i < |fibers[1..]| &&
        fibers[1..][i].id != providerId &&
        isInstalledPhase(fibers[1..][i].phase) &&
        0 <= j < |fibers[1..][i].committed| &&
        fibers[1..][i].committed[j].providerId == providerId;
      assert fibers[i + 1] == fibers[1..][i];
    }
    if exists i, j ::
      0 <= i < |fibers| &&
      fibers[i].id != providerId &&
      isInstalledPhase(fibers[i].phase) &&
      0 <= j < |fibers[i].committed| &&
      fibers[i].committed[j].providerId == providerId
    {
      var i, j :|
        0 <= i < |fibers| &&
        fibers[i].id != providerId &&
        isInstalledPhase(fibers[i].phase) &&
        0 <= j < |fibers[i].committed| &&
        fibers[i].committed[j].providerId == providerId;
      if i > 0 {
        assert fibers[1..][i - 1] == fibers[i];
      }
    }
  }
}

lemma Lemma_AllProvisionsDisjointSpec(fibers: seq<FiberRecord>, provs: seq<ScopedKey>)
  ensures allProvisionsDisjoint(fibers, provs) <==>
          (forall i :: 0 <= i < |fibers| ==> scopedKeysDisjoint(fibers[i].provides_, provs))
  decreases |fibers|
{
  if |fibers| > 0 {
    Lemma_AllProvisionsDisjointSpec(fibers[1..], provs);
    if !allProvisionsDisjoint(fibers, provs) {
      if scopedKeysDisjoint(fibers[0].provides_, provs) {
        var i :| 0 <= i < |fibers[1..]| && !scopedKeysDisjoint(fibers[1..][i].provides_, provs);
        assert fibers[i + 1] == fibers[1..][i];
      }
    }
  }
}

lemma Lemma_HasAnyBindingSpec(bindings: seq<BindingRecord>, providerId: int)
  ensures hasAnyBindingForFiber(bindings, providerId) <==>
          (exists i :: 0 <= i < |bindings| && bindings[i].providerId == providerId)
  decreases |bindings|
{
  if |bindings| > 0 {
    Lemma_HasAnyBindingSpec(bindings[1..], providerId);
    if exists i :: 0 <= i < |bindings| && bindings[i].providerId == providerId {
      var i :| 0 <= i < |bindings| && bindings[i].providerId == providerId;
      if i > 0 { assert bindings[1..][i - 1] == bindings[i]; }
    }
    if hasAnyBindingForFiber(bindings[1..], providerId) {
      var j :| 0 <= j < |bindings[1..]| && bindings[1..][j].providerId == providerId;
      assert bindings[j + 1] == bindings[1..][j];
    }
  }
}

lemma Lemma_CountPendingEffectsPositive(effects: seq<EffectRecord>, fiberId: int, idx: int)
  requires 0 <= idx < |effects|
  requires effects[idx].fiberId == fiberId && effects[idx].phase != EffectPhase.disposed
  ensures countPendingEffects(effects, fiberId) > 0
  decreases |effects|
{
  countPendingEffects_ensures(effects[1..], fiberId);
  if idx > 0 {
    Lemma_CountPendingEffectsPositive(effects[1..], fiberId, idx - 1);
  }
}

lemma Lemma_FindFiberIndexFound(fibers: seq<FiberRecord>, idx: int)
  requires 0 <= idx < |fibers|
  requires forall i, j :: 0 <= i < |fibers| && 0 <= j < |fibers| && i != j ==> fibers[i].id != fibers[j].id
  ensures findFiberIndex(fibers, fibers[idx].id) == idx
  decreases |fibers|
{
  if idx > 0 {
    assert fibers[0].id != fibers[idx].id;
    assert fibers[1..][idx - 1] == fibers[idx];
    Lemma_FindFiberIndexFound(fibers[1..], idx - 1);
  }
}

// =========================================================================
// 3. Paper Def 63 & Thm 64 — Registry Well-Formedness & Preservation
// =========================================================================

ghost predicate UniqueFiberIds(fibers: seq<FiberRecord>)
{
  forall i, j :: 0 <= i < |fibers| && 0 <= j < |fibers| && i != j ==> fibers[i].id != fibers[j].id
}

/** Paper Definition 63 (Well-Formed Registry). */
ghost predicate WellFormedRegistry(fibers: seq<FiberRecord>, bindings: seq<BindingRecord>)
{
  UniqueFiberIds(fibers) &&
  // Clause 1: every non-root fiber's parent exists in `fibers`
  (forall i :: 0 <= i < |fibers| && fibers[i].id != 0 ==>
    exists p :: 0 <= p < |fibers| && fibers[p].id == fibers[i].parentId) &&
  // Clause 2: pairwise-disjoint provisions within each `(key, realm)`
  (forall i, j :: 0 <= i < |fibers| && 0 <= j < |fibers| && i != j ==>
    scopedKeysDisjoint(fibers[i].provides_, fibers[j].provides_)) &&
  // Every binding belongs to an existing fiber
  (forall b :: 0 <= b < |bindings| ==>
    exists i :: 0 <= i < |fibers| && fibers[i].id == bindings[b].providerId) &&
  // Clauses 3 & 4: every installed fiber's committed view names existing installed providers
  (forall i, j :: 0 <= i < |fibers| && isInstalledPhase(fibers[i].phase) && 0 <= j < |fibers[i].committed| ==>
    exists m :: 0 <= m < |fibers| && fibers[m].id == fibers[i].committed[j].providerId && isInstalledPhase(fibers[m].phase))
}

/** Paper Thm 64 (O-Insert Preservation): inserting a fresh inactive fiber preserves well-formedness. */
lemma Theorem_Preservation_Insert(
  fibers: seq<FiberRecord>,
  bindings: seq<BindingRecord>,
  newId: int,
  parentId: int,
  inject: seq<ScopedKey>,
  provs: seq<ScopedKey>
)
  requires WellFormedRegistry(fibers, bindings)
  requires canInsertFiber(fibers, newId, parentId, provs)
  ensures WellFormedRegistry(
    fibers + [FiberRecord(newId, parentId, inject, provs, false, false, FiberPhase.inactive, [], 0)],
    bindings
  )
{
  var nf := FiberRecord(newId, parentId, inject, provs, false, false, FiberPhase.inactive, [], 0);
  var next := fibers + [nf];
  Lemma_HasFiberSpec(fibers, newId);
  Lemma_HasFiberSpec(fibers, parentId);
  Lemma_AllProvisionsDisjointSpec(fibers, provs);

  forall i, j | 0 <= i < |next| && 0 <= j < |next| && i != j
    ensures next[i].id != next[j].id
    ensures scopedKeysDisjoint(next[i].provides_, next[j].provides_)
  {
    if i < |fibers| && j < |fibers| {
    } else if i < |fibers| && j == |fibers| {
      assert scopedKeysDisjoint(fibers[i].provides_, provs);
    } else if i == |fibers| && j < |fibers| {
      Lemma_ScopedKeysDisjointSpec(fibers[j].provides_, provs);
      Lemma_ScopedKeysDisjointSpec(provs, fibers[j].provides_);
    }
  }

  forall i | 0 <= i < |next| && next[i].id != 0
    ensures exists p :: 0 <= p < |next| && next[p].id == next[i].parentId
  {
    if i < |fibers| {
      var p :| 0 <= p < |fibers| && fibers[p].id == fibers[i].parentId;
      assert next[p] == fibers[p];
    } else {
      var p :| 0 <= p < |fibers| && fibers[p].id == parentId;
      assert next[p] == fibers[p];
    }
  }

  forall b | 0 <= b < |bindings|
    ensures exists i :: 0 <= i < |next| && next[i].id == bindings[b].providerId
  {
    var i :| 0 <= i < |fibers| && fibers[i].id == bindings[b].providerId;
    assert next[i] == fibers[i];
  }

  forall i, j | 0 <= i < |next| && isInstalledPhase(next[i].phase) && 0 <= j < |next[i].committed|
    ensures exists m :: 0 <= m < |next| && next[m].id == next[i].committed[j].providerId && isInstalledPhase(next[m].phase)
  {
    assert i < |fibers|;
    var m :| 0 <= m < |fibers| && fibers[m].id == fibers[i].committed[j].providerId && isInstalledPhase(fibers[m].phase);
    assert next[m] == fibers[m];
  }
}

/** Paper p. 43 Key Fact: an uninstalled fiber in a well-formed registry is never named by any installed view! */
lemma Theorem_UninstalledNeverReliedUpon(
  fibers: seq<FiberRecord>,
  bindings: seq<BindingRecord>,
  idx: int
)
  requires WellFormedRegistry(fibers, bindings)
  requires 0 <= idx < |fibers|
  requires !isInstalledPhase(fibers[idx].phase)
  ensures !isReliedUpon(fibers, fibers[idx].id)
{
  Lemma_IsReliedUponSpec(fibers, fibers[idx].id);
  if isReliedUpon(fibers, fibers[idx].id) {
    var i, j :|
      0 <= i < |fibers| &&
      fibers[i].id != fibers[idx].id &&
      isInstalledPhase(fibers[i].phase) &&
      0 <= j < |fibers[i].committed| &&
      fibers[i].committed[j].providerId == fibers[idx].id;
    var m :| 0 <= m < |fibers| && fibers[m].id == fibers[idx].id && isInstalledPhase(fibers[m].phase);
    assert m == idx; // UniqueFiberIds contradicts !isInstalledPhase(fibers[idx].phase)
  }
}

/** Paper Thm 64 (O-Remove Preservation): removing a fiber approved by `canRemoveFiber` preserves well-formedness. */
lemma Theorem_Preservation_Remove(
  fibers: seq<FiberRecord>,
  bindings: seq<BindingRecord>,
  idx: int
)
  requires WellFormedRegistry(fibers, bindings)
  requires 0 <= idx < |fibers|
  requires canRemoveFiber(fibers, bindings, fibers[idx])
  ensures WellFormedRegistry(fibers[..idx] + fibers[idx + 1..], bindings)
{
  var target := fibers[idx];
  var next := fibers[..idx] + fibers[idx + 1..];
  Lemma_HasChildFiberSpec(fibers, target.id);
  Lemma_HasAnyBindingSpec(bindings, target.id);

  assert |next| == |fibers| - 1;
  assert forall i :: 0 <= i < |next| ==> next[i] == fibers[if i < idx then i else i + 1];

  forall i, j | 0 <= i < |next| && 0 <= j < |next| && i != j
    ensures next[i].id != next[j].id
    ensures scopedKeysDisjoint(next[i].provides_, next[j].provides_)
  {
    var oi := if i < idx then i else i + 1;
    var oj := if j < idx then j else j + 1;
    assert oi != oj;
    assert next[i] == fibers[oi] && next[j] == fibers[oj];
  }

  forall i | 0 <= i < |next| && next[i].id != 0
    ensures exists p :: 0 <= p < |next| && next[p].id == next[i].parentId
  {
    var oi := if i < idx then i else i + 1;
    var p :| 0 <= p < |fibers| && fibers[p].id == fibers[oi].parentId;
    assert p != idx;
    var np := if p < idx then p else p - 1;
    assert next[np] == fibers[p];
  }

  forall b | 0 <= b < |bindings|
    ensures exists i :: 0 <= i < |next| && next[i].id == bindings[b].providerId
  {
    var i :| 0 <= i < |fibers| && fibers[i].id == bindings[b].providerId;
    assert i != idx;
    var ni := if i < idx then i else i - 1;
    assert next[ni] == fibers[i];
  }

  forall i, j | 0 <= i < |next| && isInstalledPhase(next[i].phase) && 0 <= j < |next[i].committed|
    ensures exists m :: 0 <= m < |next| && next[m].id == next[i].committed[j].providerId && isInstalledPhase(next[m].phase)
  {
    var oi := if i < idx then i else i + 1;
    var m :| 0 <= m < |fibers| && fibers[m].id == fibers[oi].committed[j].providerId && isInstalledPhase(fibers[m].phase);
    assert m != idx;
    var nm := if m < idx then m else m - 1;
    assert next[nm] == fibers[m];
  }
}

// =========================================================================
// 4. Paper Thm 70, Thm 71 & Alg 6 — Spatial Ordering, Coherence & Realm Safety
// =========================================================================

/** Paper Thm 70 (Dependent-Before-Provider Ordering): a relied-upon provider can NEVER drain or complete unload. */
lemma Theorem_NoProviderUnloadWhileRelied(
  fibers: seq<FiberRecord>,
  effects: seq<EffectRecord>,
  provider: FiberRecord,
  consumerIdx: int,
  viewIdx: int
)
  requires 0 <= consumerIdx < |fibers|
  requires fibers[consumerIdx].id != provider.id
  requires isInstalledPhase(fibers[consumerIdx].phase)
  requires 0 <= viewIdx < |fibers[consumerIdx].committed|
  requires fibers[consumerIdx].committed[viewIdx].providerId == provider.id
  ensures isReliedUpon(fibers, provider.id)
  ensures !canBeginDrainEffects(fibers, provider)
  ensures !canCompleteUnload(fibers, effects, provider)
{
  Lemma_IsReliedUponSpec(fibers, provider.id);
}

/** RCU Task Pinning: a fiber with active tasks cannot drain effects or complete unload. */
lemma Theorem_NoUnloadWhileTasksActive(
  fibers: seq<FiberRecord>,
  effects: seq<EffectRecord>,
  fiber: FiberRecord
)
  requires fiber.activeTasks > 0
  ensures !canBeginDrainEffects(fibers, fiber)
  ensures !canCompleteUnload(fibers, effects, fiber)
{
}

/** Paper Thm 71 (Resolution Coherence Dichotomy): a loading fiber either finishes cleanly or diverts — never both, never stuck. */
lemma Theorem_LoadingFinishDivertPartition(
  fibers: seq<FiberRecord>,
  bindings: seq<BindingRecord>,
  fiber: FiberRecord
)
  requires fiber.phase == FiberPhase.loading
  ensures canFinishLoad(fibers, bindings, fiber) <==> !canDivertLoad(fibers, bindings, fiber)
{
}

/** Paper Algorithm 6 (Realm-Exact Locate): own binding in exact `(key, realm)` resolves to self; different realm does not alias! */
lemma Theorem_LocateOwnBindingExactRealm(
  fibers: seq<FiberRecord>,
  bindings: seq<BindingRecord>,
  idx: int,
  key: string,
  realm: int,
  fuel: int
)
  requires UniqueFiberIds(fibers)
  requires 0 <= idx < |fibers|
  requires fuel >= 1
  requires hasBindingOwnedBy(bindings, fibers[idx].id, key, realm)
  ensures locateServiceWalk(fibers, bindings, fibers[idx].id, key, realm, fuel) ==
          LocateResult(LocateStatus.ok, fibers[idx].id)
{
  Lemma_FindFiberIndexFound(fibers, idx);
}

// =========================================================================
// 5. Paper Thm 73 — Progress / No-Deadlock Under Acyclic Precedence `≺`
// =========================================================================

/**
 * Paper Thm 73 (No Deadlock on `¬relied_n` Guard):
 * Under any strict topological rank ordering of committed dependencies
 * (when every consumer holds a strictly higher rank than its committed providers),
 * if at least one fiber is `unloading` with `activeTasks == 0` and no non-unloading
 * fiber relies on an unloading provider (every dependent of an unloading provider has
 * already entered `unloading`), then the unloading fiber of MAXIMUM rank is NEVER
 * relied upon — so `canBeginDrainEffects` holds and unloading ALWAYS makes progress!
 */
lemma Theorem_NoDeadlockProgress(
  fibers: seq<FiberRecord>,
  rank: map<int, int>
)
  requires UniqueFiberIds(fibers)
  // Every fiber has a rank, and every committed dependency points to strictly lower rank (`provider ≺ consumer`)
  requires forall i :: 0 <= i < |fibers| ==> fibers[i].id in rank
  requires forall i, j ::
    0 <= i < |fibers| && isInstalledPhase(fibers[i].phase) && 0 <= j < |fibers[i].committed| ==>
      fibers[i].committed[j].providerId in rank &&
      rank[fibers[i].committed[j].providerId] < rank[fibers[i].id]
  // No other lifecycle rule (L-Leave / L-Divert) is pending on any consumer of an unloading fiber:
  // every installed fiber relying on an unloading fiber is itself `unloading`
  requires forall i, j, p ::
    0 <= i < |fibers| && isInstalledPhase(fibers[i].phase) &&
    0 <= j < |fibers[i].committed| &&
    0 <= p < |fibers| && fibers[p].id == fibers[i].committed[j].providerId &&
    fibers[p].phase == FiberPhase.unloading ==>
      fibers[i].phase == FiberPhase.unloading
  // All unloading fibers have finished their active tasks
  requires forall i :: 0 <= i < |fibers| && fibers[i].phase == FiberPhase.unloading ==> fibers[i].activeTasks == 0
  // At least one fiber is unloading
  requires exists i :: 0 <= i < |fibers| && fibers[i].phase == FiberPhase.unloading
  ensures exists u :: 0 <= u < |fibers| && canBeginDrainEffects(fibers, fibers[u])
{
  var best := FindMaxRankUnloading(fibers, rank);
  Lemma_IsReliedUponSpec(fibers, fibers[best].id);
  if isReliedUpon(fibers, fibers[best].id) {
    var c, j :|
      0 <= c < |fibers| &&
      fibers[c].id != fibers[best].id &&
      isInstalledPhase(fibers[c].phase) &&
      0 <= j < |fibers[c].committed| &&
      fibers[c].committed[j].providerId == fibers[best].id;
    assert fibers[c].phase == FiberPhase.unloading;
    assert rank[fibers[best].id] < rank[fibers[c].id];
    // Contradicts `best` having maximum rank among all unloading fibers!
  }
  assert canBeginDrainEffects(fibers, fibers[best]);
}

lemma FindMaxRankUnloading(fibers: seq<FiberRecord>, rank: map<int, int>) returns (best: int)
  requires forall i :: 0 <= i < |fibers| ==> fibers[i].id in rank
  requires exists i :: 0 <= i < |fibers| && fibers[i].phase == FiberPhase.unloading
  ensures 0 <= best < |fibers|
  ensures fibers[best].phase == FiberPhase.unloading
  ensures forall i :: 0 <= i < |fibers| && fibers[i].phase == FiberPhase.unloading ==> rank[fibers[i].id] <= rank[fibers[best].id]
{
  var init :| 0 <= init < |fibers| && fibers[init].phase == FiberPhase.unloading;
  best := init;
  var k := 0;
  while k < |fibers|
    invariant 0 <= k <= |fibers|
    invariant 0 <= best < |fibers|
    invariant fibers[best].phase == FiberPhase.unloading
    invariant forall i :: 0 <= i < k && fibers[i].phase == FiberPhase.unloading ==> rank[fibers[i].id] <= rank[fibers[best].id]
  {
    if fibers[k].phase == FiberPhase.unloading && rank[fibers[k].id] > rank[fibers[best].id] {
      best := k;
    }
    k := k + 1;
  }
}

// =========================================================================
// 6. Async Effect Safety (#353 Shared Teardown & #421 Unload Yield)
// =========================================================================

/** Single teardown execution & shared waiting (#353): no effect can both start a new teardown and share an existing one. */
lemma Theorem_EffectSingleTeardown(eff: EffectRecord)
  ensures !(canStartEffectTeardown(eff) && shouldWaitSharedTeardown(eff))
  ensures eff.phase == EffectPhase.disposed ==> !canStartEffectTeardown(eff) && !shouldWaitSharedTeardown(eff)
{
}

/** Fixes Cordis #353 & #421: a fiber CANNOT complete unload while ANY owned effect is still in `setup`, `armed`, or `tearing_down`. */
lemma Theorem_NoUnloadWhileEffectPending(
  fibers: seq<FiberRecord>,
  effects: seq<EffectRecord>,
  fiber: FiberRecord,
  effIdx: int
)
  requires 0 <= effIdx < |effects|
  requires effects[effIdx].fiberId == fiber.id
  requires effects[effIdx].phase != EffectPhase.disposed
  ensures countPendingEffects(effects, fiber.id) > 0
  ensures !canCompleteUnload(fibers, effects, fiber)
{
  Lemma_CountPendingEffectsPositive(effects, fiber.id, effIdx);
}
