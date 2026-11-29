import Wire

/-!
# London Stock Exchange Market Data v1.12

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

License: MIT No Attribution
-/

namespace Omi.LsegFxmatchingMarketdataSbeV112

/-- Md Entry Type: one byte code -/
def MdEntryType.codes : List UInt8 :=
  [0x30, 0x31, 0x32, 0x34, 0x36, 0x37, 0x38, 0x39, 0x42, 0x43, 0x45, 0x46, 0x4A, 0x4E, 0x4F, 0x57, 0x65, 0x67]

inductive MdEntryType where
  | bid -- Bid
  | offer -- Offer
  | trade -- Trade
  | openingprice -- Openingprice
  | settlementprice -- Settlementprice
  | tradingsessionhighprice -- Tradingsessionhighprice
  | tradingsessionlowprice -- Tradingsessionlowprice
  | tradingsessionvwap -- Tradingsessionvwap
  | tradevolume -- Tradevolume
  | openinterest -- Openinterest
  | impliedbid -- Impliedbid
  | impliedoffer -- Impliedoffer
  | emptybook -- Emptybook
  | sessionhighbid -- Sessionhighbid
  | sessionlowoffer -- Sessionlowoffer
  | fixingprice -- Fixingprice
  | electronicvolume -- Electronicvolume
  | thresholdlimitsandpricebandvariation -- Thresholdlimitsandpricebandvariation
  | unlisted (byte : { byte : UInt8 // byte ∉ MdEntryType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MdEntryType

def toByte : MdEntryType → UInt8
  | .bid => 0x30
  | .offer => 0x31
  | .trade => 0x32
  | .openingprice => 0x34
  | .settlementprice => 0x36
  | .tradingsessionhighprice => 0x37
  | .tradingsessionlowprice => 0x38
  | .tradingsessionvwap => 0x39
  | .tradevolume => 0x42
  | .openinterest => 0x43
  | .impliedbid => 0x45
  | .impliedoffer => 0x46
  | .emptybook => 0x4A
  | .sessionhighbid => 0x4E
  | .sessionlowoffer => 0x4F
  | .fixingprice => 0x57
  | .electronicvolume => 0x65
  | .thresholdlimitsandpricebandvariation => 0x67
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MdEntryType :=
  if byte = 0x30 then .bid
  else if byte = 0x31 then .offer
  else if byte = 0x32 then .trade
  else if byte = 0x34 then .openingprice
  else if byte = 0x36 then .settlementprice
  else if byte = 0x37 then .tradingsessionhighprice
  else if byte = 0x38 then .tradingsessionlowprice
  else if byte = 0x39 then .tradingsessionvwap
  else if byte = 0x42 then .tradevolume
  else if byte = 0x43 then .openinterest
  else if byte = 0x45 then .impliedbid
  else if byte = 0x46 then .impliedoffer
  else if byte = 0x4A then .emptybook
  else if byte = 0x4E then .sessionhighbid
  else if byte = 0x4F then .sessionlowoffer
  else if byte = 0x57 then .fixingprice
  else if byte = 0x65 then .electronicvolume
  else .thresholdlimitsandpricebandvariation

def ofByte (byte : UInt8) : MdEntryType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MdEntryType) : ofByte value.toByte = value := by
  cases value with
  | bid => decide
  | offer => decide
  | trade => decide
  | openingprice => decide
  | settlementprice => decide
  | tradingsessionhighprice => decide
  | tradingsessionlowprice => decide
  | tradingsessionvwap => decide
  | tradevolume => decide
  | openinterest => decide
  | impliedbid => decide
  | impliedoffer => decide
  | emptybook => decide
  | sessionhighbid => decide
  | sessionlowoffer => decide
  | fixingprice => decide
  | electronicvolume => decide
  | thresholdlimitsandpricebandvariation => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MdEntryType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MdEntryType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MdEntryType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MdEntryType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MdEntryType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MdEntryType

/-- Security Update Action: one byte code -/
def SecurityUpdateAction.codes : List UInt8 :=
  [0x41, 0x44, 0x4D, 0x4E]

inductive SecurityUpdateAction where
  | add -- Add
  | delete -- Delete
  | modify -- Modify
  | nochange -- Nochange
  | unlisted (byte : { byte : UInt8 // byte ∉ SecurityUpdateAction.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SecurityUpdateAction

def toByte : SecurityUpdateAction → UInt8
  | .add => 0x41
  | .delete => 0x44
  | .modify => 0x4D
  | .nochange => 0x4E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : SecurityUpdateAction :=
  if byte = 0x41 then .add
  else if byte = 0x44 then .delete
  else if byte = 0x4D then .modify
  else .nochange

def ofByte (byte : UInt8) : SecurityUpdateAction :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SecurityUpdateAction) : ofByte value.toByte = value := by
  cases value with
  | add => decide
  | delete => decide
  | modify => decide
  | nochange => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SecurityUpdateAction) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SecurityUpdateAction × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SecurityUpdateAction) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SecurityUpdateAction) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SecurityUpdateAction) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SecurityUpdateAction

/-- Binary Packet Header: 20 bytes -/
structure BinaryPacketHeader where
  msgSeqNum : BitVec 64
  sendingTime : BitVec 64
  hdrLen : BitVec 8
  hdrVer : BitVec 8
  packetLen : BitVec 16
  deriving DecidableEq, Repr

namespace BinaryPacketHeader

def encode (message : BinaryPacketHeader) : List UInt8 :=
  encodeUIntLE 8 message.msgSeqNum
    ++ (encodeUIntLE 8 message.sendingTime
    ++ (encodeUIntLE 1 message.hdrLen
    ++ (encodeUIntLE 1 message.hdrVer
    ++ (encodeUIntLE 2 message.packetLen))))

def decode (bytes : List UInt8) : Option (BinaryPacketHeader × List UInt8) := do
  let (msgSeqNum, bytes) ← decodeUIntLE 8 bytes
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (hdrLen, bytes) ← decodeUIntLE 1 bytes
  let (hdrVer, bytes) ← decodeUIntLE 1 bytes
  let (packetLen, bytes) ← decodeUIntLE 2 bytes
  pure ({ msgSeqNum, sendingTime, hdrLen, hdrVer, packetLen }, bytes)

@[simp] theorem encode_length (message : BinaryPacketHeader) : (encode message).length = 20 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : BinaryPacketHeader) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : BinaryPacketHeader) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end BinaryPacketHeader

/-- Admin Heartbeat: 0 bytes -/
structure AdminHeartbeat where
  deriving DecidableEq, Repr

namespace AdminHeartbeat

def encode (_ : AdminHeartbeat) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (AdminHeartbeat × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : AdminHeartbeat) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : AdminHeartbeat) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end AdminHeartbeat

/-- End Marker: 0 bytes -/
structure EndMarker where
  deriving DecidableEq, Repr

namespace EndMarker

def encode (_ : EndMarker) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (EndMarker × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : EndMarker) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : EndMarker) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end EndMarker

/-- M D Full Refresh No M D Entries Group: 18 bytes -/
structure MDFullRefreshNoMDEntriesGroup where
  mdEntryType : MdEntryType
  mdEntryPx : BitVec 64
  mdEntrySize : BitVec 64
  numberofOrders : BitVec 8
  deriving DecidableEq, Repr

namespace MDFullRefreshNoMDEntriesGroup

def encode (message : MDFullRefreshNoMDEntriesGroup) : List UInt8 :=
  MdEntryType.encode message.mdEntryType
    ++ (encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySize
    ++ (encodeUInt 1 message.numberofOrders)))

def decode (bytes : List UInt8) : Option (MDFullRefreshNoMDEntriesGroup × List UInt8) := do
  let (mdEntryType, bytes) ← MdEntryType.decode bytes
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySize, bytes) ← decodeUIntLE 8 bytes
  let (numberofOrders, bytes) ← decodeUInt 1 bytes
  pure ({ mdEntryType, mdEntryPx, mdEntrySize, numberofOrders }, bytes)

@[simp] theorem encode_length (message : MDFullRefreshNoMDEntriesGroup) : (encode message).length = 18 := by
  unfold encode
  simp only [List.length_append, MdEntryType.encode_length, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : MDFullRefreshNoMDEntriesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MDFullRefreshNoMDEntriesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MdEntryType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end MDFullRefreshNoMDEntriesGroup

/-- M D Full Refresh No M D Entries Groups -/
structure MDFullRefreshNoMDEntriesGroups where
  blockLength : BitVec 16
  mDFullRefreshNoMDEntriesGroup : Bounded 2 MDFullRefreshNoMDEntriesGroup
  deriving DecidableEq, Repr

namespace MDFullRefreshNoMDEntriesGroups

def encode (message : MDFullRefreshNoMDEntriesGroups) : List UInt8 :=
  encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.mDFullRefreshNoMDEntriesGroup.val.length)
    ++ (encodeMany MDFullRefreshNoMDEntriesGroup.encode message.mDFullRefreshNoMDEntriesGroup.val))

def decode (bytes : List UInt8) : Option (MDFullRefreshNoMDEntriesGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (numInGroup, bytes) ← decodeUIntLE 2 bytes
  let (mDFullRefreshNoMDEntriesGroup_, bytes) ← decodeMany MDFullRefreshNoMDEntriesGroup.decode numInGroup.toNat bytes
  if fits_mDFullRefreshNoMDEntriesGroup : mDFullRefreshNoMDEntriesGroup_.length < 256 ^ 2 then
    pure ({ blockLength, mDFullRefreshNoMDEntriesGroup := ⟨mDFullRefreshNoMDEntriesGroup_, fits_mDFullRefreshNoMDEntriesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MDFullRefreshNoMDEntriesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MDFullRefreshNoMDEntriesGroups) : (encode message).length ≤ 1179634 := by
  have bound_mDFullRefreshNoMDEntriesGroup := message.mDFullRefreshNoMDEntriesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeMany_length_const MDFullRefreshNoMDEntriesGroup.encode 18 MDFullRefreshNoMDEntriesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MDFullRefreshNoMDEntriesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 MDFullRefreshNoMDEntriesGroup.encode MDFullRefreshNoMDEntriesGroup.decode MDFullRefreshNoMDEntriesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.mDFullRefreshNoMDEntriesGroup.length_lt]
  rfl

end MDFullRefreshNoMDEntriesGroups

/-- Md Full Refresh -/
structure MdFullRefresh where
  lastMsgSeqNumProcessed : BitVec 64
  securityId : BitVec 32
  sequenceNumber : BitVec 64
  transactTime : BitVec 64
  securityType : BitVec 8
  globalSeqNum : BitVec 32
  mDFullRefreshNoMDEntriesGroups : MDFullRefreshNoMDEntriesGroups
  deriving DecidableEq, Repr

namespace MdFullRefresh

def encode (message : MdFullRefresh) : List UInt8 :=
  encodeUIntLE 8 message.lastMsgSeqNumProcessed
    ++ (encodeUIntLE 4 message.securityId
    ++ (encodeUIntLE 8 message.sequenceNumber
    ++ (encodeUIntLE 8 message.transactTime
    ++ (encodeUInt 1 message.securityType
    ++ (encodeUIntLE 4 message.globalSeqNum
    ++ (MDFullRefreshNoMDEntriesGroups.encode message.mDFullRefreshNoMDEntriesGroups))))))

def decode (bytes : List UInt8) : Option (MdFullRefresh × List UInt8) := do
  let (lastMsgSeqNumProcessed, bytes) ← decodeUIntLE 8 bytes
  let (securityId, bytes) ← decodeUIntLE 4 bytes
  let (sequenceNumber, bytes) ← decodeUIntLE 8 bytes
  let (transactTime, bytes) ← decodeUIntLE 8 bytes
  let (securityType, bytes) ← decodeUInt 1 bytes
  let (globalSeqNum, bytes) ← decodeUIntLE 4 bytes
  let (mDFullRefreshNoMDEntriesGroups, bytes) ← MDFullRefreshNoMDEntriesGroups.decode bytes
  pure ({ lastMsgSeqNumProcessed, securityId, sequenceNumber, transactTime, securityType, globalSeqNum, mDFullRefreshNoMDEntriesGroups }, bytes)

theorem encode_length_pos (message : MdFullRefresh) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MdFullRefresh) : (encode message).length ≤ 1179667 := by
  have bound_mDFullRefreshNoMDEntriesGroups := MDFullRefreshNoMDEntriesGroups.encode_length_le message.mDFullRefreshNoMDEntriesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MdFullRefresh) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [MDFullRefreshNoMDEntriesGroups.decode_encode, some_bind]
  rfl

end MdFullRefresh

/-- M D Incremental Refresh No M D Entries Group: 19 bytes -/
structure MDIncrementalRefreshNoMDEntriesGroup where
  mdUpdateAction : BitVec 8
  mdEntryType : MdEntryType
  mdEntryPx : BitVec 64
  mdEntrySize : BitVec 64
  numberofOrders : BitVec 8
  deriving DecidableEq, Repr

namespace MDIncrementalRefreshNoMDEntriesGroup

def encode (message : MDIncrementalRefreshNoMDEntriesGroup) : List UInt8 :=
  encodeUInt 1 message.mdUpdateAction
    ++ (MdEntryType.encode message.mdEntryType
    ++ (encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySize
    ++ (encodeUInt 1 message.numberofOrders))))

def decode (bytes : List UInt8) : Option (MDIncrementalRefreshNoMDEntriesGroup × List UInt8) := do
  let (mdUpdateAction, bytes) ← decodeUInt 1 bytes
  let (mdEntryType, bytes) ← MdEntryType.decode bytes
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySize, bytes) ← decodeUIntLE 8 bytes
  let (numberofOrders, bytes) ← decodeUInt 1 bytes
  pure ({ mdUpdateAction, mdEntryType, mdEntryPx, mdEntrySize, numberofOrders }, bytes)

@[simp] theorem encode_length (message : MDIncrementalRefreshNoMDEntriesGroup) : (encode message).length = 19 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, MdEntryType.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : MDIncrementalRefreshNoMDEntriesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MDIncrementalRefreshNoMDEntriesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, MdEntryType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end MDIncrementalRefreshNoMDEntriesGroup

/-- M D Incremental Refresh No M D Entries Groups -/
structure MDIncrementalRefreshNoMDEntriesGroups where
  blockLength : BitVec 16
  mDIncrementalRefreshNoMDEntriesGroup : Bounded 2 MDIncrementalRefreshNoMDEntriesGroup
  deriving DecidableEq, Repr

namespace MDIncrementalRefreshNoMDEntriesGroups

def encode (message : MDIncrementalRefreshNoMDEntriesGroups) : List UInt8 :=
  encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.mDIncrementalRefreshNoMDEntriesGroup.val.length)
    ++ (encodeMany MDIncrementalRefreshNoMDEntriesGroup.encode message.mDIncrementalRefreshNoMDEntriesGroup.val))

def decode (bytes : List UInt8) : Option (MDIncrementalRefreshNoMDEntriesGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (numInGroup, bytes) ← decodeUIntLE 2 bytes
  let (mDIncrementalRefreshNoMDEntriesGroup_, bytes) ← decodeMany MDIncrementalRefreshNoMDEntriesGroup.decode numInGroup.toNat bytes
  if fits_mDIncrementalRefreshNoMDEntriesGroup : mDIncrementalRefreshNoMDEntriesGroup_.length < 256 ^ 2 then
    pure ({ blockLength, mDIncrementalRefreshNoMDEntriesGroup := ⟨mDIncrementalRefreshNoMDEntriesGroup_, fits_mDIncrementalRefreshNoMDEntriesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MDIncrementalRefreshNoMDEntriesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MDIncrementalRefreshNoMDEntriesGroups) : (encode message).length ≤ 1245169 := by
  have bound_mDIncrementalRefreshNoMDEntriesGroup := message.mDIncrementalRefreshNoMDEntriesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeMany_length_const MDIncrementalRefreshNoMDEntriesGroup.encode 19 MDIncrementalRefreshNoMDEntriesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MDIncrementalRefreshNoMDEntriesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 MDIncrementalRefreshNoMDEntriesGroup.encode MDIncrementalRefreshNoMDEntriesGroup.decode MDIncrementalRefreshNoMDEntriesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.mDIncrementalRefreshNoMDEntriesGroup.length_lt]
  rfl

end MDIncrementalRefreshNoMDEntriesGroups

/-- Md Incremental Refresh -/
structure MdIncrementalRefresh where
  securityId : BitVec 32
  sequenceNumber : BitVec 64
  transactTime : BitVec 64
  globalSeqNum : BitVec 32
  mDIncrementalRefreshNoMDEntriesGroups : MDIncrementalRefreshNoMDEntriesGroups
  deriving DecidableEq, Repr

namespace MdIncrementalRefresh

def encode (message : MdIncrementalRefresh) : List UInt8 :=
  encodeUIntLE 4 message.securityId
    ++ (encodeUIntLE 8 message.sequenceNumber
    ++ (encodeUIntLE 8 message.transactTime
    ++ (encodeUIntLE 4 message.globalSeqNum
    ++ (MDIncrementalRefreshNoMDEntriesGroups.encode message.mDIncrementalRefreshNoMDEntriesGroups))))

def decode (bytes : List UInt8) : Option (MdIncrementalRefresh × List UInt8) := do
  let (securityId, bytes) ← decodeUIntLE 4 bytes
  let (sequenceNumber, bytes) ← decodeUIntLE 8 bytes
  let (transactTime, bytes) ← decodeUIntLE 8 bytes
  let (globalSeqNum, bytes) ← decodeUIntLE 4 bytes
  let (mDIncrementalRefreshNoMDEntriesGroups, bytes) ← MDIncrementalRefreshNoMDEntriesGroups.decode bytes
  pure ({ securityId, sequenceNumber, transactTime, globalSeqNum, mDIncrementalRefreshNoMDEntriesGroups }, bytes)

theorem encode_length_pos (message : MdIncrementalRefresh) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MdIncrementalRefresh) : (encode message).length ≤ 1245193 := by
  have bound_mDIncrementalRefreshNoMDEntriesGroups := MDIncrementalRefreshNoMDEntriesGroups.encode_length_le message.mDIncrementalRefreshNoMDEntriesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : MdIncrementalRefresh) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [MDIncrementalRefreshNoMDEntriesGroups.decode_encode, some_bind]
  rfl

end MdIncrementalRefresh

/-- Trade Date: 4 bytes -/
structure TradeDate where
  year : BitVec 16
  month : BitVec 8
  day : BitVec 8
  deriving DecidableEq, Repr

namespace TradeDate

def encode (message : TradeDate) : List UInt8 :=
  encodeUIntLE 2 message.year
    ++ (encodeUInt 1 message.month
    ++ (encodeUInt 1 message.day))

def decode (bytes : List UInt8) : Option (TradeDate × List UInt8) := do
  let (year, bytes) ← decodeUIntLE 2 bytes
  let (month, bytes) ← decodeUInt 1 bytes
  let (day, bytes) ← decodeUInt 1 bytes
  pure ({ year, month, day }, bytes)

@[simp] theorem encode_length (message : TradeDate) : (encode message).length = 4 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : TradeDate) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TradeDate) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end TradeDate

/-- Settl Date: 4 bytes -/
structure SettlDate where
  year : BitVec 16
  month : BitVec 8
  day : BitVec 8
  deriving DecidableEq, Repr

namespace SettlDate

def encode (message : SettlDate) : List UInt8 :=
  encodeUIntLE 2 message.year
    ++ (encodeUInt 1 message.month
    ++ (encodeUInt 1 message.day))

def decode (bytes : List UInt8) : Option (SettlDate × List UInt8) := do
  let (year, bytes) ← decodeUIntLE 2 bytes
  let (month, bytes) ← decodeUInt 1 bytes
  let (day, bytes) ← decodeUInt 1 bytes
  pure ({ year, month, day }, bytes)

@[simp] theorem encode_length (message : SettlDate) : (encode message).length = 4 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : SettlDate) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SettlDate) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end SettlDate

/-- M D Incremental Refresh Trades No M D Entries Group: 29 bytes -/
structure MDIncrementalRefreshTradesNoMDEntriesGroup where
  transactTime : BitVec 64
  settlDate : SettlDate
  mdEntryPx : BitVec 64
  mdEntrySize : BitVec 64
  aggressorSide : BitVec 8
  deriving DecidableEq, Repr

namespace MDIncrementalRefreshTradesNoMDEntriesGroup

def encode (message : MDIncrementalRefreshTradesNoMDEntriesGroup) : List UInt8 :=
  encodeUIntLE 8 message.transactTime
    ++ (SettlDate.encode message.settlDate
    ++ (encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySize
    ++ (encodeUInt 1 message.aggressorSide))))

def decode (bytes : List UInt8) : Option (MDIncrementalRefreshTradesNoMDEntriesGroup × List UInt8) := do
  let (transactTime, bytes) ← decodeUIntLE 8 bytes
  let (settlDate, bytes) ← SettlDate.decode bytes
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySize, bytes) ← decodeUIntLE 8 bytes
  let (aggressorSide, bytes) ← decodeUInt 1 bytes
  pure ({ transactTime, settlDate, mdEntryPx, mdEntrySize, aggressorSide }, bytes)

@[simp] theorem encode_length (message : MDIncrementalRefreshTradesNoMDEntriesGroup) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, SettlDate.encode_length, encodeUInt_length]

theorem encode_length_pos (message : MDIncrementalRefreshTradesNoMDEntriesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MDIncrementalRefreshTradesNoMDEntriesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, SettlDate.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end MDIncrementalRefreshTradesNoMDEntriesGroup

/-- M D Incremental Refresh Trades No M D Entries Groups -/
structure MDIncrementalRefreshTradesNoMDEntriesGroups where
  blockLength : BitVec 16
  mDIncrementalRefreshTradesNoMDEntriesGroup : Bounded 2 MDIncrementalRefreshTradesNoMDEntriesGroup
  deriving DecidableEq, Repr

namespace MDIncrementalRefreshTradesNoMDEntriesGroups

def encode (message : MDIncrementalRefreshTradesNoMDEntriesGroups) : List UInt8 :=
  encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.mDIncrementalRefreshTradesNoMDEntriesGroup.val.length)
    ++ (encodeMany MDIncrementalRefreshTradesNoMDEntriesGroup.encode message.mDIncrementalRefreshTradesNoMDEntriesGroup.val))

def decode (bytes : List UInt8) : Option (MDIncrementalRefreshTradesNoMDEntriesGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (numInGroup, bytes) ← decodeUIntLE 2 bytes
  let (mDIncrementalRefreshTradesNoMDEntriesGroup_, bytes) ← decodeMany MDIncrementalRefreshTradesNoMDEntriesGroup.decode numInGroup.toNat bytes
  if fits_mDIncrementalRefreshTradesNoMDEntriesGroup : mDIncrementalRefreshTradesNoMDEntriesGroup_.length < 256 ^ 2 then
    pure ({ blockLength, mDIncrementalRefreshTradesNoMDEntriesGroup := ⟨mDIncrementalRefreshTradesNoMDEntriesGroup_, fits_mDIncrementalRefreshTradesNoMDEntriesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MDIncrementalRefreshTradesNoMDEntriesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MDIncrementalRefreshTradesNoMDEntriesGroups) : (encode message).length ≤ 1900519 := by
  have bound_mDIncrementalRefreshTradesNoMDEntriesGroup := message.mDIncrementalRefreshTradesNoMDEntriesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeMany_length_const MDIncrementalRefreshTradesNoMDEntriesGroup.encode 29 MDIncrementalRefreshTradesNoMDEntriesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MDIncrementalRefreshTradesNoMDEntriesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 MDIncrementalRefreshTradesNoMDEntriesGroup.encode MDIncrementalRefreshTradesNoMDEntriesGroup.decode MDIncrementalRefreshTradesNoMDEntriesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.mDIncrementalRefreshTradesNoMDEntriesGroup.length_lt]
  rfl

end MDIncrementalRefreshTradesNoMDEntriesGroups

/-- Md Incremental Refresh Trades -/
structure MdIncrementalRefreshTrades where
  securityId : BitVec 32
  tradeDate : TradeDate
  globalSeqNum : BitVec 32
  mDIncrementalRefreshTradesNoMDEntriesGroups : MDIncrementalRefreshTradesNoMDEntriesGroups
  deriving DecidableEq, Repr

namespace MdIncrementalRefreshTrades

def encode (message : MdIncrementalRefreshTrades) : List UInt8 :=
  encodeUIntLE 4 message.securityId
    ++ (TradeDate.encode message.tradeDate
    ++ (encodeUIntLE 4 message.globalSeqNum
    ++ (MDIncrementalRefreshTradesNoMDEntriesGroups.encode message.mDIncrementalRefreshTradesNoMDEntriesGroups)))

def decode (bytes : List UInt8) : Option (MdIncrementalRefreshTrades × List UInt8) := do
  let (securityId, bytes) ← decodeUIntLE 4 bytes
  let (tradeDate, bytes) ← TradeDate.decode bytes
  let (globalSeqNum, bytes) ← decodeUIntLE 4 bytes
  let (mDIncrementalRefreshTradesNoMDEntriesGroups, bytes) ← MDIncrementalRefreshTradesNoMDEntriesGroups.decode bytes
  pure ({ securityId, tradeDate, globalSeqNum, mDIncrementalRefreshTradesNoMDEntriesGroups }, bytes)

theorem encode_length_pos (message : MdIncrementalRefreshTrades) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MdIncrementalRefreshTrades) : (encode message).length ≤ 1900531 := by
  have bound_mDIncrementalRefreshTradesNoMDEntriesGroups := MDIncrementalRefreshTradesNoMDEntriesGroups.encode_length_le message.mDIncrementalRefreshTradesNoMDEntriesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, TradeDate.encode_length]
  omega

@[simp] theorem decode_encode (message : MdIncrementalRefreshTrades) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TradeDate.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [MDIncrementalRefreshTradesNoMDEntriesGroups.decode_encode, some_bind]
  rfl

end MdIncrementalRefreshTrades

/-- Snapshot Conflation Interval: 5 bytes -/
structure SnapshotConflationInterval where
  hour : BitVec 8
  minute : BitVec 8
  second : BitVec 8
  millisecond : BitVec 16
  deriving DecidableEq, Repr

namespace SnapshotConflationInterval

def encode (message : SnapshotConflationInterval) : List UInt8 :=
  encodeUInt 1 message.hour
    ++ (encodeUInt 1 message.minute
    ++ (encodeUInt 1 message.second
    ++ (encodeUIntLE 2 message.millisecond)))

def decode (bytes : List UInt8) : Option (SnapshotConflationInterval × List UInt8) := do
  let (hour, bytes) ← decodeUInt 1 bytes
  let (minute, bytes) ← decodeUInt 1 bytes
  let (second, bytes) ← decodeUInt 1 bytes
  let (millisecond, bytes) ← decodeUIntLE 2 bytes
  pure ({ hour, minute, second, millisecond }, bytes)

@[simp] theorem encode_length (message : SnapshotConflationInterval) : (encode message).length = 5 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : SnapshotConflationInterval) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SnapshotConflationInterval) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end SnapshotConflationInterval

/-- Inc Refresh Conflation Interval: 5 bytes -/
structure IncRefreshConflationInterval where
  hour : BitVec 8
  minute : BitVec 8
  second : BitVec 8
  millisecond : BitVec 16
  deriving DecidableEq, Repr

namespace IncRefreshConflationInterval

def encode (message : IncRefreshConflationInterval) : List UInt8 :=
  encodeUInt 1 message.hour
    ++ (encodeUInt 1 message.minute
    ++ (encodeUInt 1 message.second
    ++ (encodeUIntLE 2 message.millisecond)))

def decode (bytes : List UInt8) : Option (IncRefreshConflationInterval × List UInt8) := do
  let (hour, bytes) ← decodeUInt 1 bytes
  let (minute, bytes) ← decodeUInt 1 bytes
  let (second, bytes) ← decodeUInt 1 bytes
  let (millisecond, bytes) ← decodeUIntLE 2 bytes
  pure ({ hour, minute, second, millisecond }, bytes)

@[simp] theorem encode_length (message : IncRefreshConflationInterval) : (encode message).length = 5 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : IncRefreshConflationInterval) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : IncRefreshConflationInterval) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end IncRefreshConflationInterval

/-- Trades Feed Conflation Interval: 5 bytes -/
structure TradesFeedConflationInterval where
  hour : BitVec 8
  minute : BitVec 8
  second : BitVec 8
  millisecond : BitVec 16
  deriving DecidableEq, Repr

namespace TradesFeedConflationInterval

def encode (message : TradesFeedConflationInterval) : List UInt8 :=
  encodeUInt 1 message.hour
    ++ (encodeUInt 1 message.minute
    ++ (encodeUInt 1 message.second
    ++ (encodeUIntLE 2 message.millisecond)))

def decode (bytes : List UInt8) : Option (TradesFeedConflationInterval × List UInt8) := do
  let (hour, bytes) ← decodeUInt 1 bytes
  let (minute, bytes) ← decodeUInt 1 bytes
  let (second, bytes) ← decodeUInt 1 bytes
  let (millisecond, bytes) ← decodeUIntLE 2 bytes
  pure ({ hour, minute, second, millisecond }, bytes)

@[simp] theorem encode_length (message : TradesFeedConflationInterval) : (encode message).length = 5 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : TradesFeedConflationInterval) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TradesFeedConflationInterval) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end TradesFeedConflationInterval

/-- Security Definition Conflation Interval: 5 bytes -/
structure SecurityDefinitionConflationInterval where
  hour : BitVec 8
  minute : BitVec 8
  second : BitVec 8
  millisecond : BitVec 16
  deriving DecidableEq, Repr

namespace SecurityDefinitionConflationInterval

def encode (message : SecurityDefinitionConflationInterval) : List UInt8 :=
  encodeUInt 1 message.hour
    ++ (encodeUInt 1 message.minute
    ++ (encodeUInt 1 message.second
    ++ (encodeUIntLE 2 message.millisecond)))

def decode (bytes : List UInt8) : Option (SecurityDefinitionConflationInterval × List UInt8) := do
  let (hour, bytes) ← decodeUInt 1 bytes
  let (minute, bytes) ← decodeUInt 1 bytes
  let (second, bytes) ← decodeUInt 1 bytes
  let (millisecond, bytes) ← decodeUIntLE 2 bytes
  pure ({ hour, minute, second, millisecond }, bytes)

@[simp] theorem encode_length (message : SecurityDefinitionConflationInterval) : (encode message).length = 5 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length]

theorem encode_length_pos (message : SecurityDefinitionConflationInterval) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityDefinitionConflationInterval) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end SecurityDefinitionConflationInterval

/-- Security Definition: 74 bytes -/
structure SecurityDefinition where
  securityUpdateAction : SecurityUpdateAction
  lastUpdateTime : BitVec 64
  symbol : Alpha 16
  securityId : BitVec 32
  securityIdSource : BitVec 8
  securityType : BitVec 8
  settlDate : SettlDate
  currency1 : Alpha 3
  currency2 : Alpha 3
  ratePrecision : BitVec 8
  leftDps : BitVec 8
  rightDps : BitVec 8
  cls : BitVec 8
  bookDepthPriceThreshold : BitVec 64
  snapshotConflationInterval : SnapshotConflationInterval
  incRefreshConflationInterval : IncRefreshConflationInterval
  tradesFeedConflationInterval : TradesFeedConflationInterval
  securityDefinitionConflationInterval : SecurityDefinitionConflationInterval
  depthOfBook : BitVec 8
  deriving DecidableEq, Repr

namespace SecurityDefinition

def encode (message : SecurityDefinition) : List UInt8 :=
  SecurityUpdateAction.encode message.securityUpdateAction
    ++ (encodeUIntLE 8 message.lastUpdateTime
    ++ (Alpha.encode message.symbol
    ++ (encodeUIntLE 4 message.securityId
    ++ (encodeUInt 1 message.securityIdSource
    ++ (encodeUInt 1 message.securityType
    ++ (SettlDate.encode message.settlDate
    ++ (Alpha.encode message.currency1
    ++ (Alpha.encode message.currency2
    ++ (encodeUInt 1 message.ratePrecision
    ++ (encodeUInt 1 message.leftDps
    ++ (encodeUInt 1 message.rightDps
    ++ (encodeUInt 1 message.cls
    ++ (encodeUIntLE 8 message.bookDepthPriceThreshold
    ++ (SnapshotConflationInterval.encode message.snapshotConflationInterval
    ++ (IncRefreshConflationInterval.encode message.incRefreshConflationInterval
    ++ (TradesFeedConflationInterval.encode message.tradesFeedConflationInterval
    ++ (SecurityDefinitionConflationInterval.encode message.securityDefinitionConflationInterval
    ++ (encodeUInt 1 message.depthOfBook))))))))))))))))))

def decode (bytes : List UInt8) : Option (SecurityDefinition × List UInt8) := do
  let (securityUpdateAction, bytes) ← SecurityUpdateAction.decode bytes
  let (lastUpdateTime, bytes) ← decodeUIntLE 8 bytes
  let (symbol, bytes) ← Alpha.decode 16 bytes
  let (securityId, bytes) ← decodeUIntLE 4 bytes
  let (securityIdSource, bytes) ← decodeUInt 1 bytes
  let (securityType, bytes) ← decodeUInt 1 bytes
  let (settlDate, bytes) ← SettlDate.decode bytes
  let (currency1, bytes) ← Alpha.decode 3 bytes
  let (currency2, bytes) ← Alpha.decode 3 bytes
  let (ratePrecision, bytes) ← decodeUInt 1 bytes
  let (leftDps, bytes) ← decodeUInt 1 bytes
  let (rightDps, bytes) ← decodeUInt 1 bytes
  let (cls, bytes) ← decodeUInt 1 bytes
  let (bookDepthPriceThreshold, bytes) ← decodeUIntLE 8 bytes
  let (snapshotConflationInterval, bytes) ← SnapshotConflationInterval.decode bytes
  let (incRefreshConflationInterval, bytes) ← IncRefreshConflationInterval.decode bytes
  let (tradesFeedConflationInterval, bytes) ← TradesFeedConflationInterval.decode bytes
  let (securityDefinitionConflationInterval, bytes) ← SecurityDefinitionConflationInterval.decode bytes
  let (depthOfBook, bytes) ← decodeUInt 1 bytes
  pure ({ securityUpdateAction, lastUpdateTime, symbol, securityId, securityIdSource, securityType, settlDate, currency1, currency2, ratePrecision, leftDps, rightDps, cls, bookDepthPriceThreshold, snapshotConflationInterval, incRefreshConflationInterval, tradesFeedConflationInterval, securityDefinitionConflationInterval, depthOfBook }, bytes)

@[simp] theorem encode_length (message : SecurityDefinition) : (encode message).length = 74 := by
  unfold encode
  simp only [List.length_append, SecurityUpdateAction.encode_length, encodeUIntLE_length, Alpha.encode_length, encodeUInt_length, SettlDate.encode_length, SnapshotConflationInterval.encode_length, IncRefreshConflationInterval.encode_length, TradesFeedConflationInterval.encode_length, SecurityDefinitionConflationInterval.encode_length]

theorem encode_length_pos (message : SecurityDefinition) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityDefinition) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, SecurityUpdateAction.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, SettlDate.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, SnapshotConflationInterval.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, IncRefreshConflationInterval.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TradesFeedConflationInterval.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SecurityDefinitionConflationInterval.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end SecurityDefinition

/-- M D Statistic No M D Entries Group: 29 bytes -/
structure MDStatisticNoMDEntriesGroup where
  mdEntryType : MdEntryType
  transactTime : BitVec 64
  mdEntryPx : BitVec 64
  mdEntrySize : BitVec 64
  noTrades : BitVec 32
  deriving DecidableEq, Repr

namespace MDStatisticNoMDEntriesGroup

def encode (message : MDStatisticNoMDEntriesGroup) : List UInt8 :=
  MdEntryType.encode message.mdEntryType
    ++ (encodeUIntLE 8 message.transactTime
    ++ (encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySize
    ++ (encodeUIntLE 4 message.noTrades))))

def decode (bytes : List UInt8) : Option (MDStatisticNoMDEntriesGroup × List UInt8) := do
  let (mdEntryType, bytes) ← MdEntryType.decode bytes
  let (transactTime, bytes) ← decodeUIntLE 8 bytes
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySize, bytes) ← decodeUIntLE 8 bytes
  let (noTrades, bytes) ← decodeUIntLE 4 bytes
  pure ({ mdEntryType, transactTime, mdEntryPx, mdEntrySize, noTrades }, bytes)

@[simp] theorem encode_length (message : MDStatisticNoMDEntriesGroup) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, MdEntryType.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : MDStatisticNoMDEntriesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MDStatisticNoMDEntriesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MdEntryType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MDStatisticNoMDEntriesGroup

/-- M D Statistic No M D Entries Groups -/
structure MDStatisticNoMDEntriesGroups where
  blockLength : BitVec 16
  mDStatisticNoMDEntriesGroup : Bounded 2 MDStatisticNoMDEntriesGroup
  deriving DecidableEq, Repr

namespace MDStatisticNoMDEntriesGroups

def encode (message : MDStatisticNoMDEntriesGroups) : List UInt8 :=
  encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.mDStatisticNoMDEntriesGroup.val.length)
    ++ (encodeMany MDStatisticNoMDEntriesGroup.encode message.mDStatisticNoMDEntriesGroup.val))

def decode (bytes : List UInt8) : Option (MDStatisticNoMDEntriesGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (numInGroup, bytes) ← decodeUIntLE 2 bytes
  let (mDStatisticNoMDEntriesGroup_, bytes) ← decodeMany MDStatisticNoMDEntriesGroup.decode numInGroup.toNat bytes
  if fits_mDStatisticNoMDEntriesGroup : mDStatisticNoMDEntriesGroup_.length < 256 ^ 2 then
    pure ({ blockLength, mDStatisticNoMDEntriesGroup := ⟨mDStatisticNoMDEntriesGroup_, fits_mDStatisticNoMDEntriesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MDStatisticNoMDEntriesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MDStatisticNoMDEntriesGroups) : (encode message).length ≤ 1900519 := by
  have bound_mDStatisticNoMDEntriesGroup := message.mDStatisticNoMDEntriesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeMany_length_const MDStatisticNoMDEntriesGroup.encode 29 MDStatisticNoMDEntriesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MDStatisticNoMDEntriesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 MDStatisticNoMDEntriesGroup.encode MDStatisticNoMDEntriesGroup.decode MDStatisticNoMDEntriesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.mDStatisticNoMDEntriesGroup.length_lt]
  rfl

end MDStatisticNoMDEntriesGroups

/-- Md Statistic -/
structure MdStatistic where
  securityId : BitVec 32
  lastUpdateTime : BitVec 64
  globalSeqNum : BitVec 32
  settlDate : SettlDate
  mdStatisticStartDate : BitVec 64
  mdStatisticEndDate : BitVec 64
  mDStatisticNoMDEntriesGroups : MDStatisticNoMDEntriesGroups
  deriving DecidableEq, Repr

namespace MdStatistic

def encode (message : MdStatistic) : List UInt8 :=
  encodeUIntLE 4 message.securityId
    ++ (encodeUIntLE 8 message.lastUpdateTime
    ++ (encodeUIntLE 4 message.globalSeqNum
    ++ (SettlDate.encode message.settlDate
    ++ (encodeUIntLE 8 message.mdStatisticStartDate
    ++ (encodeUIntLE 8 message.mdStatisticEndDate
    ++ (MDStatisticNoMDEntriesGroups.encode message.mDStatisticNoMDEntriesGroups))))))

def decode (bytes : List UInt8) : Option (MdStatistic × List UInt8) := do
  let (securityId, bytes) ← decodeUIntLE 4 bytes
  let (lastUpdateTime, bytes) ← decodeUIntLE 8 bytes
  let (globalSeqNum, bytes) ← decodeUIntLE 4 bytes
  let (settlDate, bytes) ← SettlDate.decode bytes
  let (mdStatisticStartDate, bytes) ← decodeUIntLE 8 bytes
  let (mdStatisticEndDate, bytes) ← decodeUIntLE 8 bytes
  let (mDStatisticNoMDEntriesGroups, bytes) ← MDStatisticNoMDEntriesGroups.decode bytes
  pure ({ securityId, lastUpdateTime, globalSeqNum, settlDate, mdStatisticStartDate, mdStatisticEndDate, mDStatisticNoMDEntriesGroups }, bytes)

theorem encode_length_pos (message : MdStatistic) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MdStatistic) : (encode message).length ≤ 1900555 := by
  have bound_mDStatisticNoMDEntriesGroups := MDStatisticNoMDEntriesGroups.encode_length_le message.mDStatisticNoMDEntriesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, SettlDate.encode_length]
  omega

@[simp] theorem decode_encode (message : MdStatistic) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, SettlDate.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [MDStatisticNoMDEntriesGroups.decode_encode, some_bind]
  rfl

end MdStatistic

/-- Any Payload, selected by Template Id -/
inductive Payload where
  | adminHeartbeat (message : AdminHeartbeat) -- 10
  | endMarker (message : EndMarker) -- 110
  | mdFullRefresh (message : MdFullRefresh) -- 20
  | mdIncrementalRefresh (message : MdIncrementalRefresh) -- 21
  | mdIncrementalRefreshTrades (message : MdIncrementalRefreshTrades) -- 111
  | securityDefinition (message : SecurityDefinition) -- 18
  | mdStatistic (message : MdStatistic) -- 30
  deriving DecidableEq, Repr

namespace Payload

/-- The Template Id each message is sent under -/
def tag : Payload → BitVec 16
  | .adminHeartbeat _ => 10
  | .endMarker _ => 110
  | .mdFullRefresh _ => 20
  | .mdIncrementalRefresh _ => 21
  | .mdIncrementalRefreshTrades _ => 111
  | .securityDefinition _ => 18
  | .mdStatistic _ => 30

def encode : Payload → List UInt8
  | .adminHeartbeat message => AdminHeartbeat.encode message
  | .endMarker message => EndMarker.encode message
  | .mdFullRefresh message => MdFullRefresh.encode message
  | .mdIncrementalRefresh message => MdIncrementalRefresh.encode message
  | .mdIncrementalRefreshTrades message => MdIncrementalRefreshTrades.encode message
  | .securityDefinition message => SecurityDefinition.encode message
  | .mdStatistic message => MdStatistic.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 1900555 := by
  cases message with
  | adminHeartbeat inner =>
    simp only [encode, AdminHeartbeat.encode_length]
    omega
  | endMarker inner =>
    simp only [encode, EndMarker.encode_length]
    omega
  | mdFullRefresh inner =>
    have bound_inner := MdFullRefresh.encode_length_le inner
    simp only [encode]
    omega
  | mdIncrementalRefresh inner =>
    have bound_inner := MdIncrementalRefresh.encode_length_le inner
    simp only [encode]
    omega
  | mdIncrementalRefreshTrades inner =>
    have bound_inner := MdIncrementalRefreshTrades.encode_length_le inner
    simp only [encode]
    omega
  | securityDefinition inner =>
    simp only [encode, SecurityDefinition.encode_length]
    omega
  | mdStatistic inner =>
    have bound_inner := MdStatistic.encode_length_le inner
    simp only [encode]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 10 then (AdminHeartbeat.decode bytes).map fun (message, rest) => (.adminHeartbeat message, rest)
  else if tag = 110 then (EndMarker.decode bytes).map fun (message, rest) => (.endMarker message, rest)
  else if tag = 20 then (MdFullRefresh.decode bytes).map fun (message, rest) => (.mdFullRefresh message, rest)
  else if tag = 21 then (MdIncrementalRefresh.decode bytes).map fun (message, rest) => (.mdIncrementalRefresh message, rest)
  else if tag = 111 then (MdIncrementalRefreshTrades.decode bytes).map fun (message, rest) => (.mdIncrementalRefreshTrades message, rest)
  else if tag = 18 then (SecurityDefinition.decode bytes).map fun (message, rest) => (.securityDefinition message, rest)
  else if tag = 30 then (MdStatistic.decode bytes).map fun (message, rest) => (.mdStatistic message, rest)
  else none

@[simp] theorem decode_encode (message : Payload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end Payload

/-- Message -/
structure Message where
  blockLength : BitVec 16
  schemaId : BitVec 16
  version : BitVec 16
  payload : Payload
  deriving DecidableEq, Repr

namespace Message

def encode (message : Message) : List UInt8 :=
  encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 (Payload.tag message.payload)
    ++ (encodeUIntLE 2 message.schemaId
    ++ (encodeUIntLE 2 message.version
    ++ (Payload.encode message.payload))))

def decode (bytes : List UInt8) : Option (Message × List UInt8) := do
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (templateId, bytes) ← decodeUIntLE 2 bytes
  let (schemaId, bytes) ← decodeUIntLE 2 bytes
  let (version, bytes) ← decodeUIntLE 2 bytes
  let (payload, bytes) ← Payload.decode templateId bytes
  pure ({ blockLength, schemaId, version, payload }, bytes)

theorem encode_length_pos (message : Message) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Message) : (encode message).length ≤ 1900563 := by
  unfold encode
  cases message.payload with
  | adminHeartbeat inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, AdminHeartbeat.encode_length]
    omega
  | endMarker inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, EndMarker.encode_length]
    omega
  | mdFullRefresh inner =>
    have bound_inner := MdFullRefresh.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | mdIncrementalRefresh inner =>
    have bound_inner := MdIncrementalRefresh.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | mdIncrementalRefreshTrades inner =>
    have bound_inner := MdIncrementalRefreshTrades.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega
  | securityDefinition inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, SecurityDefinition.encode_length]
    omega
  | mdStatistic inner =>
    have bound_inner := MdStatistic.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
    omega

@[simp] theorem decode_encode (message : Message) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Payload.decode_encode, some_bind]
  rfl

end Message

/-- Packet -/
structure Packet where
  binaryPacketHeader : BinaryPacketHeader
  message : List Message
  deriving DecidableEq, Repr

namespace Packet

def encode (message : Packet) : List UInt8 :=
  BinaryPacketHeader.encode message.binaryPacketHeader
    ++ (encodeMany Message.encode message.message)

def decode (bytes : List UInt8) : Option Packet := do
  let (binaryPacketHeader, bytes) ← BinaryPacketHeader.decode bytes
  let message ← decodeAll Message.decode bytes.length bytes
  pure { binaryPacketHeader, message }

theorem encode_length_pos (message : Packet) : (encode message).length > 0 := by
  unfold encode
  simp only [BinaryPacketHeader.encode_length, List.length_append]
  omega

theorem decode_encode (message : Packet) : decode (encode message) = some message := by
  unfold decode encode
  rw [BinaryPacketHeader.decode_encode, some_bind]
  dsimp only
  rw [decodeAll_encodeMany Message.encode Message.decode Message.decode_encode Message.encode_length_pos message.message _ (encodeMany_length_ge Message.encode Message.encode_length_pos message.message), some_bind]
  rfl

end Packet

end Omi.LsegFxmatchingMarketdataSbeV112
