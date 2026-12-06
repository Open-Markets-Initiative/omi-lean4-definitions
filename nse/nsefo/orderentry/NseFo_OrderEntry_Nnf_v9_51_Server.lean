import Wire

/-!
# National Stock Exchange of India Ltd Order Entry v9.51

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: St Broker Eligibility Per Mkt is a bit field set, proven as its 2 byte integer rather than bit
by bit

Note: Sign On Request Out Message is selected by more than one code: each is a constructor of its
own over the one record, so the code read is the code written back

Note: St Stock Eligible Indicators is a bit field set, proven as its 2 byte integer rather than bit
by bit

Note: System Information Out Message is selected by more than one code: each is a constructor of its
own over the one record, so the code read is the code written back

Note: Cryptographic Payload is keyed on Message Length, the length framing it, and closes that frame
behind 108 fixed bytes: it is read as the arm as wide as what the frame leaves (124 being Existing
Encryption Tail, 16 bytes, 136 being New Encryption Tail, 28 bytes)

Note: Security Eligibility Flags is a bit field set, proven as its 1 byte integer rather than bit by
bit

Note: St Eligibility Indicators is a bit field set, proven as its 2 byte integer rather than bit by
bit

Note: St Purpose is a bit field set, proven as its 2 byte integer rather than bit by bit

Note: a Inner Transaction Code of any value but 7305 or 7306 or 7320 or 7324 or 7325 or 7326 reads
Local Database Record Bytes: the value is carried with the proof no case lists it, so what is read
is written back

Note: St Bcast Destination is a bit field set, proven as its 2 byte integer rather than bit by bit

Note: Market Status Body is selected by more than one code: each is a constructor of its own over
the one record, so the code read is the code written back

Note: Download Logon Record is selected by more than one code: each is a constructor of its own over
the one record, so the code read is the code written back

Note: a Inner Transaction Code of any value but 6501 or 6511 or 6521 or 6531 or 6571 or 7338 or 2301
or 2321 reads Download Record Bytes: the value is carried with the proof no case lists it, so what
is read is written back

Note: St Order Flags is a bit field set, proven as its 2 byte integer rather than bit by bit

Note: Additional Order Flags is a bit field set, proven as its 1 byte integer rather than bit by bit

Note: Order Response Message is selected by more than one code: each is a constructor of its own
over the one record, so the code read is the code written back

Note: Spread Order Response Message is selected by more than one code: each is a constructor of its
own over the one record, so the code read is the code written back

Note: Trade Confirmation Message is selected by more than one code: each is a constructor of its own
over the one record, so the code read is the code written back

Note: Report Header Body is selected by more than one code: each is a constructor of its own over
the one record, so the code read is the code written back

Note: Report Statistics Body is selected by more than one code: each is a constructor of its own
over the one record, so the code read is the code written back

Note: Report Trailer Body is selected by more than one code: each is a constructor of its own over
the one record, so the code read is the code written back

Note: Spread Report Header Body is selected by more than one code: each is a constructor of its own
over the one record, so the code read is the code written back

Note: Spread Report Statistics Body is selected by more than one code: each is a constructor of its
own over the one record, so the code read is the code written back

Note: User Address Unlock Approve Message is selected by more than one code: each is a constructor
of its own over the one record, so the code read is the code written back

Note: Giveup Confirmation Message is selected by more than one code: each is a constructor of its
own over the one record, so the code read is the code written back

Note: Cancellation Confirmation Body is keyed on Message Length, the length framing it, and closes
that frame behind 40 fixed bytes: it is read as the arm as wide as what the frame leaves (316 being
Order Entry Body, 276 bytes, 480 being Spread Order Body, 440 bytes)

Note: Trade Inquiry Message is selected by more than one code: each is a constructor of its own over
the one record, so the code read is the code written back

Note: Server Message's body has no bound its 2 byte Message Length must fit, so every message
carries the proof its own encoding fits: the record is its body with that proof, checked as the
frame is read

License: MIT No Attribution
-/

namespace Omi.NseNsefoOrderentryNnfV951Server

/-- Delete Flag: one byte code -/
def DeleteFlag.codes : List UInt8 :=
  [0x59, 0x4E]

inductive DeleteFlag where
  | deleted -- Deleted
  | notDeleted -- Not Deleted
  | unlisted (byte : { byte : UInt8 // byte ∉ DeleteFlag.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace DeleteFlag

def toByte : DeleteFlag → UInt8
  | .deleted => 0x59
  | .notDeleted => 0x4E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : DeleteFlag :=
  if byte = 0x59 then .deleted
  else .notDeleted

def ofByte (byte : UInt8) : DeleteFlag :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : DeleteFlag) : ofByte value.toByte = value := by
  cases value with
  | deleted => decide
  | notDeleted => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : DeleteFlag) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (DeleteFlag × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : DeleteFlag) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : DeleteFlag) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : DeleteFlag) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end DeleteFlag

/-- Participant Status: one byte code -/
def ParticipantStatus.codes : List UInt8 :=
  [0x53, 0x41]

inductive ParticipantStatus where
  | suspended -- Suspended
  | active -- Active
  | unlisted (byte : { byte : UInt8 // byte ∉ ParticipantStatus.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ParticipantStatus

def toByte : ParticipantStatus → UInt8
  | .suspended => 0x53
  | .active => 0x41
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ParticipantStatus :=
  if byte = 0x53 then .suspended
  else .active

def ofByte (byte : UInt8) : ParticipantStatus :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ParticipantStatus) : ofByte value.toByte = value := by
  cases value with
  | suspended => decide
  | active => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ParticipantStatus) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ParticipantStatus × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ParticipantStatus) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ParticipantStatus) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ParticipantStatus) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ParticipantStatus

/-- Participant Type: one byte code -/
def ParticipantType.codes : List UInt8 :=
  [0x49, 0x43, 0x53]

inductive ParticipantType where
  | initiator -- Initiator
  | competitor -- Competitor
  | solicitor -- Solicitor
  | unlisted (byte : { byte : UInt8 // byte ∉ ParticipantType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ParticipantType

def toByte : ParticipantType → UInt8
  | .initiator => 0x49
  | .competitor => 0x43
  | .solicitor => 0x53
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ParticipantType :=
  if byte = 0x49 then .initiator
  else if byte = 0x43 then .competitor
  else .solicitor

def ofByte (byte : UInt8) : ParticipantType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ParticipantType) : ofByte value.toByte = value := by
  cases value with
  | initiator => decide
  | competitor => decide
  | solicitor => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ParticipantType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ParticipantType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ParticipantType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ParticipantType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ParticipantType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ParticipantType

/-- Modified Cancelled By: one byte code -/
def ModifiedCancelledBy.codes : List UInt8 :=
  [0x54, 0x42, 0x4D, 0x43]

inductive ModifiedCancelledBy where
  | trader -- Trader
  | branchManager -- Branch Manager
  | corporateManager -- Corporate Manager
  | exchange -- Exchange
  | unlisted (byte : { byte : UInt8 // byte ∉ ModifiedCancelledBy.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ModifiedCancelledBy

def toByte : ModifiedCancelledBy → UInt8
  | .trader => 0x54
  | .branchManager => 0x42
  | .corporateManager => 0x4D
  | .exchange => 0x43
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ModifiedCancelledBy :=
  if byte = 0x54 then .trader
  else if byte = 0x42 then .branchManager
  else if byte = 0x4D then .corporateManager
  else .exchange

def ofByte (byte : UInt8) : ModifiedCancelledBy :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ModifiedCancelledBy) : ofByte value.toByte = value := by
  cases value with
  | trader => decide
  | branchManager => decide
  | corporateManager => decide
  | exchange => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ModifiedCancelledBy) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ModifiedCancelledBy × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ModifiedCancelledBy) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ModifiedCancelledBy) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ModifiedCancelledBy) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ModifiedCancelledBy

/-- Mkt Type: one byte code -/
def MktType.codes : List UInt8 :=
  [0x31, 0x32, 0x33, 0x34]

inductive MktType where
  | normalMarket -- Normal Market
  | oddLotMarket -- Odd Lot Market
  | spotMarket -- Spot Market
  | auctionMarket -- Auction Market
  | unlisted (byte : { byte : UInt8 // byte ∉ MktType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MktType

def toByte : MktType → UInt8
  | .normalMarket => 0x31
  | .oddLotMarket => 0x32
  | .spotMarket => 0x33
  | .auctionMarket => 0x34
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MktType :=
  if byte = 0x31 then .normalMarket
  else if byte = 0x32 then .oddLotMarket
  else if byte = 0x33 then .spotMarket
  else .auctionMarket

def ofByte (byte : UInt8) : MktType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MktType) : ofByte value.toByte = value := by
  cases value with
  | normalMarket => decide
  | oddLotMarket => decide
  | spotMarket => decide
  | auctionMarket => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MktType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MktType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MktType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MktType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MktType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MktType

/-- Sign On Request Out Message: 238 bytes -/
structure SignOnRequestOutMessage where
  userId : BitVec 32
  reserved8 : Alpha 8
  password : Alpha 8
  secondReserved8 : Alpha 8
  newPassword : Alpha 8
  traderName : Alpha 26
  lastPasswordChangeDate : BitVec 32
  brokerId : Alpha 5
  reserved1 : Alpha 1
  branchId : BitVec 16
  versionNumber : BitVec 32
  endTime : BitVec 32
  secondReserved1 : Alpha 1
  colour : Alpha 50
  thirdReserved1 : Alpha 1
  userType : BitVec 16
  sequenceNumber : Alpha 8
  reserved14 : Alpha 14
  brokerStatus : Alpha 1
  showIndex : Alpha 1
  stBrokerEligibilityPerMkt : BitVec 16
  memberType : BitVec 16
  clearingStatus : Alpha 1
  brokerName : Alpha 25
  reserved16 : Alpha 16
  secondReserved16 : Alpha 16
  thirdReserved16 : Alpha 16
  deriving DecidableEq, Repr

namespace SignOnRequestOutMessage

def encode (message : SignOnRequestOutMessage) : List UInt8 :=
  encodeUInt 4 message.userId
    ++ (Alpha.encode message.reserved8
    ++ (Alpha.encode message.password
    ++ (Alpha.encode message.secondReserved8
    ++ (Alpha.encode message.newPassword
    ++ (Alpha.encode message.traderName
    ++ (encodeUInt 4 message.lastPasswordChangeDate
    ++ (Alpha.encode message.brokerId
    ++ (Alpha.encode message.reserved1
    ++ (encodeUInt 2 message.branchId
    ++ (encodeUInt 4 message.versionNumber
    ++ (encodeUInt 4 message.endTime
    ++ (Alpha.encode message.secondReserved1
    ++ (Alpha.encode message.colour
    ++ (Alpha.encode message.thirdReserved1
    ++ (encodeUInt 2 message.userType
    ++ (Alpha.encode message.sequenceNumber
    ++ (Alpha.encode message.reserved14
    ++ (Alpha.encode message.brokerStatus
    ++ (Alpha.encode message.showIndex
    ++ (encodeUInt 2 message.stBrokerEligibilityPerMkt
    ++ (encodeUInt 2 message.memberType
    ++ (Alpha.encode message.clearingStatus
    ++ (Alpha.encode message.brokerName
    ++ (Alpha.encode message.reserved16
    ++ (Alpha.encode message.secondReserved16
    ++ (Alpha.encode message.thirdReserved16))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (SignOnRequestOutMessage × List UInt8) := do
  let (userId, bytes) ← decodeUInt 4 bytes
  let (reserved8, bytes) ← Alpha.decode 8 bytes
  let (password, bytes) ← Alpha.decode 8 bytes
  let (secondReserved8, bytes) ← Alpha.decode 8 bytes
  let (newPassword, bytes) ← Alpha.decode 8 bytes
  let (traderName, bytes) ← Alpha.decode 26 bytes
  let (lastPasswordChangeDate, bytes) ← decodeUInt 4 bytes
  let (brokerId, bytes) ← Alpha.decode 5 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (branchId, bytes) ← decodeUInt 2 bytes
  let (versionNumber, bytes) ← decodeUInt 4 bytes
  let (endTime, bytes) ← decodeUInt 4 bytes
  let (secondReserved1, bytes) ← Alpha.decode 1 bytes
  let (colour, bytes) ← Alpha.decode 50 bytes
  let (thirdReserved1, bytes) ← Alpha.decode 1 bytes
  let (userType, bytes) ← decodeUInt 2 bytes
  let (sequenceNumber, bytes) ← Alpha.decode 8 bytes
  let (reserved14, bytes) ← Alpha.decode 14 bytes
  let (brokerStatus, bytes) ← Alpha.decode 1 bytes
  let (showIndex, bytes) ← Alpha.decode 1 bytes
  let (stBrokerEligibilityPerMkt, bytes) ← decodeUInt 2 bytes
  let (memberType, bytes) ← decodeUInt 2 bytes
  let (clearingStatus, bytes) ← Alpha.decode 1 bytes
  let (brokerName, bytes) ← Alpha.decode 25 bytes
  let (reserved16, bytes) ← Alpha.decode 16 bytes
  let (secondReserved16, bytes) ← Alpha.decode 16 bytes
  let (thirdReserved16, bytes) ← Alpha.decode 16 bytes
  pure ({ userId, reserved8, password, secondReserved8, newPassword, traderName, lastPasswordChangeDate, brokerId, reserved1, branchId, versionNumber, endTime, secondReserved1, colour, thirdReserved1, userType, sequenceNumber, reserved14, brokerStatus, showIndex, stBrokerEligibilityPerMkt, memberType, clearingStatus, brokerName, reserved16, secondReserved16, thirdReserved16 }, bytes)

@[simp] theorem encode_length (message : SignOnRequestOutMessage) : (encode message).length = 238 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : SignOnRequestOutMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : SignOnRequestOutMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : SignOnRequestOutMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end SignOnRequestOutMessage

/-- Sign Off Request Out Message: 149 bytes -/
structure SignOffRequestOutMessage where
  userId : BitVec 32
  reserved145 : Alpha 145
  deriving DecidableEq, Repr

namespace SignOffRequestOutMessage

def encode (message : SignOffRequestOutMessage) : List UInt8 :=
  encodeUInt 4 message.userId
    ++ (Alpha.encode message.reserved145)

def decode (bytes : List UInt8) : Option (SignOffRequestOutMessage × List UInt8) := do
  let (userId, bytes) ← decodeUInt 4 bytes
  let (reserved145, bytes) ← Alpha.decode 145 bytes
  pure ({ userId, reserved145 }, bytes)

@[simp] theorem encode_length (message : SignOffRequestOutMessage) : (encode message).length = 149 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : SignOffRequestOutMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SignOffRequestOutMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : SignOffRequestOutMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end SignOffRequestOutMessage

/-- St Market Status: 8 bytes -/
structure StMarketStatus where
  marketStatusNormal : BitVec 16
  marketStatusOddlot : BitVec 16
  marketStatusSpot : BitVec 16
  marketStatusAuction : BitVec 16
  deriving DecidableEq, Repr

namespace StMarketStatus

def encode (message : StMarketStatus) : List UInt8 :=
  encodeUInt 2 message.marketStatusNormal
    ++ (encodeUInt 2 message.marketStatusOddlot
    ++ (encodeUInt 2 message.marketStatusSpot
    ++ (encodeUInt 2 message.marketStatusAuction)))

def decode (bytes : List UInt8) : Option (StMarketStatus × List UInt8) := do
  let (marketStatusNormal, bytes) ← decodeUInt 2 bytes
  let (marketStatusOddlot, bytes) ← decodeUInt 2 bytes
  let (marketStatusSpot, bytes) ← decodeUInt 2 bytes
  let (marketStatusAuction, bytes) ← decodeUInt 2 bytes
  pure ({ marketStatusNormal, marketStatusOddlot, marketStatusSpot, marketStatusAuction }, bytes)

@[simp] theorem encode_length (message : StMarketStatus) : (encode message).length = 8 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]

theorem encode_length_pos (message : StMarketStatus) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StMarketStatus) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end StMarketStatus

/-- St Ex Market Status: 8 bytes -/
structure StExMarketStatus where
  exMarketStatusNormal : BitVec 16
  exMarketStatusOddlot : BitVec 16
  exMarketStatusSpot : BitVec 16
  exMarketStatusAuction : BitVec 16
  deriving DecidableEq, Repr

namespace StExMarketStatus

def encode (message : StExMarketStatus) : List UInt8 :=
  encodeUInt 2 message.exMarketStatusNormal
    ++ (encodeUInt 2 message.exMarketStatusOddlot
    ++ (encodeUInt 2 message.exMarketStatusSpot
    ++ (encodeUInt 2 message.exMarketStatusAuction)))

def decode (bytes : List UInt8) : Option (StExMarketStatus × List UInt8) := do
  let (exMarketStatusNormal, bytes) ← decodeUInt 2 bytes
  let (exMarketStatusOddlot, bytes) ← decodeUInt 2 bytes
  let (exMarketStatusSpot, bytes) ← decodeUInt 2 bytes
  let (exMarketStatusAuction, bytes) ← decodeUInt 2 bytes
  pure ({ exMarketStatusNormal, exMarketStatusOddlot, exMarketStatusSpot, exMarketStatusAuction }, bytes)

@[simp] theorem encode_length (message : StExMarketStatus) : (encode message).length = 8 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]

theorem encode_length_pos (message : StExMarketStatus) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StExMarketStatus) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end StExMarketStatus

/-- St Pl Market Status: 8 bytes -/
structure StPlMarketStatus where
  plMarketStatusNormal : BitVec 16
  plMarketStatusOddlot : BitVec 16
  plMarketStatusSpot : BitVec 16
  plMarketStatusAuction : BitVec 16
  deriving DecidableEq, Repr

namespace StPlMarketStatus

def encode (message : StPlMarketStatus) : List UInt8 :=
  encodeUInt 2 message.plMarketStatusNormal
    ++ (encodeUInt 2 message.plMarketStatusOddlot
    ++ (encodeUInt 2 message.plMarketStatusSpot
    ++ (encodeUInt 2 message.plMarketStatusAuction)))

def decode (bytes : List UInt8) : Option (StPlMarketStatus × List UInt8) := do
  let (plMarketStatusNormal, bytes) ← decodeUInt 2 bytes
  let (plMarketStatusOddlot, bytes) ← decodeUInt 2 bytes
  let (plMarketStatusSpot, bytes) ← decodeUInt 2 bytes
  let (plMarketStatusAuction, bytes) ← decodeUInt 2 bytes
  pure ({ plMarketStatusNormal, plMarketStatusOddlot, plMarketStatusSpot, plMarketStatusAuction }, bytes)

@[simp] theorem encode_length (message : StPlMarketStatus) : (encode message).length = 8 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]

theorem encode_length_pos (message : StPlMarketStatus) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StPlMarketStatus) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end StPlMarketStatus

/-- System Information Out Message: 66 bytes -/
structure SystemInformationOutMessage where
  stMarketStatus : StMarketStatus
  stExMarketStatus : StExMarketStatus
  stPlMarketStatus : StPlMarketStatus
  updatePortfolio : Alpha 1
  reserved1 : Alpha 1
  marketIndex : BitVec 32
  defaultSettlementPeriodNormal : BitVec 16
  defaultSettlementPeriodSpot : BitVec 16
  defaultSettlementPeriodAuction : BitVec 16
  competitorPeriod : BitVec 16
  solicitorPeriod : BitVec 16
  warningPercent : BitVec 16
  volumeFreezePercent : BitVec 16
  snapQuoteTime : BitVec 16
  reserved2 : Alpha 2
  boardLotQuantity : BitVec 32
  tickSize : BitVec 32
  maximumGtcDays : BitVec 16
  stStockEligibleIndicators : BitVec 16
  disclosedQuantityPercentAllowed : BitVec 16
  riskFreeInterestRate : BitVec 32
  deriving DecidableEq, Repr

namespace SystemInformationOutMessage

def encode (message : SystemInformationOutMessage) : List UInt8 :=
  StMarketStatus.encode message.stMarketStatus
    ++ (StExMarketStatus.encode message.stExMarketStatus
    ++ (StPlMarketStatus.encode message.stPlMarketStatus
    ++ (Alpha.encode message.updatePortfolio
    ++ (Alpha.encode message.reserved1
    ++ (encodeUInt 4 message.marketIndex
    ++ (encodeUInt 2 message.defaultSettlementPeriodNormal
    ++ (encodeUInt 2 message.defaultSettlementPeriodSpot
    ++ (encodeUInt 2 message.defaultSettlementPeriodAuction
    ++ (encodeUInt 2 message.competitorPeriod
    ++ (encodeUInt 2 message.solicitorPeriod
    ++ (encodeUInt 2 message.warningPercent
    ++ (encodeUInt 2 message.volumeFreezePercent
    ++ (encodeUInt 2 message.snapQuoteTime
    ++ (Alpha.encode message.reserved2
    ++ (encodeUInt 4 message.boardLotQuantity
    ++ (encodeUInt 4 message.tickSize
    ++ (encodeUInt 2 message.maximumGtcDays
    ++ (encodeUInt 2 message.stStockEligibleIndicators
    ++ (encodeUInt 2 message.disclosedQuantityPercentAllowed
    ++ (encodeUInt 4 message.riskFreeInterestRate))))))))))))))))))))

def decode (bytes : List UInt8) : Option (SystemInformationOutMessage × List UInt8) := do
  let (stMarketStatus, bytes) ← StMarketStatus.decode bytes
  let (stExMarketStatus, bytes) ← StExMarketStatus.decode bytes
  let (stPlMarketStatus, bytes) ← StPlMarketStatus.decode bytes
  let (updatePortfolio, bytes) ← Alpha.decode 1 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (marketIndex, bytes) ← decodeUInt 4 bytes
  let (defaultSettlementPeriodNormal, bytes) ← decodeUInt 2 bytes
  let (defaultSettlementPeriodSpot, bytes) ← decodeUInt 2 bytes
  let (defaultSettlementPeriodAuction, bytes) ← decodeUInt 2 bytes
  let (competitorPeriod, bytes) ← decodeUInt 2 bytes
  let (solicitorPeriod, bytes) ← decodeUInt 2 bytes
  let (warningPercent, bytes) ← decodeUInt 2 bytes
  let (volumeFreezePercent, bytes) ← decodeUInt 2 bytes
  let (snapQuoteTime, bytes) ← decodeUInt 2 bytes
  let (reserved2, bytes) ← Alpha.decode 2 bytes
  let (boardLotQuantity, bytes) ← decodeUInt 4 bytes
  let (tickSize, bytes) ← decodeUInt 4 bytes
  let (maximumGtcDays, bytes) ← decodeUInt 2 bytes
  let (stStockEligibleIndicators, bytes) ← decodeUInt 2 bytes
  let (disclosedQuantityPercentAllowed, bytes) ← decodeUInt 2 bytes
  let (riskFreeInterestRate, bytes) ← decodeUInt 4 bytes
  pure ({ stMarketStatus, stExMarketStatus, stPlMarketStatus, updatePortfolio, reserved1, marketIndex, defaultSettlementPeriodNormal, defaultSettlementPeriodSpot, defaultSettlementPeriodAuction, competitorPeriod, solicitorPeriod, warningPercent, volumeFreezePercent, snapQuoteTime, reserved2, boardLotQuantity, tickSize, maximumGtcDays, stStockEligibleIndicators, disclosedQuantityPercentAllowed, riskFreeInterestRate }, bytes)

@[simp] theorem encode_length (message : SystemInformationOutMessage) : (encode message).length = 66 := by
  unfold encode
  simp only [List.length_append, StMarketStatus.encode_length, StExMarketStatus.encode_length, StPlMarketStatus.encode_length, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : SystemInformationOutMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SystemInformationOutMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, StMarketStatus.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, StExMarketStatus.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, StPlMarketStatus.decode_encode, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : SystemInformationOutMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end SystemInformationOutMessage

/-- Existing Encryption Tail: 16 bytes -/
structure ExistingEncryptionTail where
  cryptographicIv : Alpha 16
  deriving DecidableEq, Repr

namespace ExistingEncryptionTail

def encode (message : ExistingEncryptionTail) : List UInt8 :=
  Alpha.encode message.cryptographicIv

def decode (bytes : List UInt8) : Option (ExistingEncryptionTail × List UInt8) := do
  let (cryptographicIv, bytes) ← Alpha.decode 16 bytes
  pure ({ cryptographicIv }, bytes)

@[simp] theorem encode_length (message : ExistingEncryptionTail) : (encode message).length = 16 := by
  unfold encode
  simp only [Alpha.encode_length]

theorem encode_length_pos (message : ExistingEncryptionTail) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ExistingEncryptionTail) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [Alpha.decode_encode, some_bind]
  rfl

end ExistingEncryptionTail

/-- New Encryption Tail: 28 bytes -/
structure NewEncryptionTail where
  staticCryptographicIv : Alpha 8
  dynamicCryptographicIv : BitVec 64
  cryptographicAdditionalKey : Alpha 12
  deriving DecidableEq, Repr

namespace NewEncryptionTail

def encode (message : NewEncryptionTail) : List UInt8 :=
  Alpha.encode message.staticCryptographicIv
    ++ (encodeUInt 8 message.dynamicCryptographicIv
    ++ (Alpha.encode message.cryptographicAdditionalKey))

def decode (bytes : List UInt8) : Option (NewEncryptionTail × List UInt8) := do
  let (staticCryptographicIv, bytes) ← Alpha.decode 8 bytes
  let (dynamicCryptographicIv, bytes) ← decodeUInt 8 bytes
  let (cryptographicAdditionalKey, bytes) ← Alpha.decode 12 bytes
  pure ({ staticCryptographicIv, dynamicCryptographicIv, cryptographicAdditionalKey }, bytes)

@[simp] theorem encode_length (message : NewEncryptionTail) : (encode message).length = 28 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : NewEncryptionTail) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : NewEncryptionTail) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end NewEncryptionTail

/-- Gateway Router Response Message -/
structure GatewayRouterResponseMessage where
  boxId : BitVec 16
  brokerId : Alpha 5
  filler : Alpha 1
  ipAddress : Alpha 16
  port : BitVec 32
  sessionKey : Alpha 8
  cryptographicKey : Alpha 32
  cryptographicPayload : ExistingEncryptionTail ⊕ (NewEncryptionTail)
  deriving DecidableEq, Repr

namespace GatewayRouterResponseMessage

def encode (message : GatewayRouterResponseMessage) : List UInt8 :=
  encodeUInt 2 message.boxId
    ++ (Alpha.encode message.brokerId
    ++ (Alpha.encode message.filler
    ++ (Alpha.encode message.ipAddress
    ++ (encodeUInt 4 message.port
    ++ (Alpha.encode message.sessionKey
    ++ (Alpha.encode message.cryptographicKey
    ++ (encodeEither ExistingEncryptionTail.encode (NewEncryptionTail.encode) message.cryptographicPayload)))))))

def decode (bytes : List UInt8) : Option GatewayRouterResponseMessage := do
  let (boxId, bytes) ← decodeUInt 2 bytes
  let (brokerId, bytes) ← Alpha.decode 5 bytes
  let (filler, bytes) ← Alpha.decode 1 bytes
  let (ipAddress, bytes) ← Alpha.decode 16 bytes
  let (port, bytes) ← decodeUInt 4 bytes
  let (sessionKey, bytes) ← Alpha.decode 8 bytes
  let (cryptographicKey, bytes) ← Alpha.decode 32 bytes
  let cryptographicPayload ← decodeByWidth 16 (decodeWhole ExistingEncryptionTail.decode) ((decodeWhole NewEncryptionTail.decode)) bytes
  pure { boxId, brokerId, filler, ipAddress, port, sessionKey, cryptographicKey, cryptographicPayload }

theorem encode_length_pos (message : GatewayRouterResponseMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

theorem decode_encode (message : GatewayRouterResponseMessage) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeByWidth_encodeEither ExistingEncryptionTail.encode (decodeWhole ExistingEncryptionTail.decode) (NewEncryptionTail.encode) ((decodeWhole NewEncryptionTail.decode)) 16 ExistingEncryptionTail.encode_length (by intro item; simp [NewEncryptionTail.encode_length]) (decodeWhole_encode ExistingEncryptionTail.encode ExistingEncryptionTail.decode ExistingEncryptionTail.decode_encode) ((decodeWhole_encode NewEncryptionTail.encode NewEncryptionTail.decode NewEncryptionTail.decode_encode)), some_bind]
  rfl

end GatewayRouterResponseMessage

/-- Update Local Database Header Message: 2 bytes -/
structure UpdateLocalDatabaseHeaderMessage where
  reserved2 : Alpha 2
  deriving DecidableEq, Repr

namespace UpdateLocalDatabaseHeaderMessage

def encode (message : UpdateLocalDatabaseHeaderMessage) : List UInt8 :=
  Alpha.encode message.reserved2

def decode (bytes : List UInt8) : Option (UpdateLocalDatabaseHeaderMessage × List UInt8) := do
  let (reserved2, bytes) ← Alpha.decode 2 bytes
  pure ({ reserved2 }, bytes)

@[simp] theorem encode_length (message : UpdateLocalDatabaseHeaderMessage) : (encode message).length = 2 := by
  unfold encode
  simp only [Alpha.encode_length]

theorem encode_length_pos (message : UpdateLocalDatabaseHeaderMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : UpdateLocalDatabaseHeaderMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : UpdateLocalDatabaseHeaderMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end UpdateLocalDatabaseHeaderMessage

/-- Update Local Database Trailer Message: 2 bytes -/
structure UpdateLocalDatabaseTrailerMessage where
  reserved2 : Alpha 2
  deriving DecidableEq, Repr

namespace UpdateLocalDatabaseTrailerMessage

def encode (message : UpdateLocalDatabaseTrailerMessage) : List UInt8 :=
  Alpha.encode message.reserved2

def decode (bytes : List UInt8) : Option (UpdateLocalDatabaseTrailerMessage × List UInt8) := do
  let (reserved2, bytes) ← Alpha.decode 2 bytes
  pure ({ reserved2 }, bytes)

@[simp] theorem encode_length (message : UpdateLocalDatabaseTrailerMessage) : (encode message).length = 2 := by
  unfold encode
  simp only [Alpha.encode_length]

theorem encode_length_pos (message : UpdateLocalDatabaseTrailerMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : UpdateLocalDatabaseTrailerMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : UpdateLocalDatabaseTrailerMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end UpdateLocalDatabaseTrailerMessage

/-- Sec Info: 30 bytes -/
structure SecInfo where
  instrumentName : Alpha 6
  symbol : Alpha 10
  series : Alpha 2
  expiryDate : BitVec 32
  strikePrice : BitVec 32
  optionType : Alpha 2
  caLevel : BitVec 16
  deriving DecidableEq, Repr

namespace SecInfo

def encode (message : SecInfo) : List UInt8 :=
  Alpha.encode message.instrumentName
    ++ (Alpha.encode message.symbol
    ++ (Alpha.encode message.series
    ++ (encodeUInt 4 message.expiryDate
    ++ (encodeUInt 4 message.strikePrice
    ++ (Alpha.encode message.optionType
    ++ (encodeUInt 2 message.caLevel))))))

def decode (bytes : List UInt8) : Option (SecInfo × List UInt8) := do
  let (instrumentName, bytes) ← Alpha.decode 6 bytes
  let (symbol, bytes) ← Alpha.decode 10 bytes
  let (series, bytes) ← Alpha.decode 2 bytes
  let (expiryDate, bytes) ← decodeUInt 4 bytes
  let (strikePrice, bytes) ← decodeUInt 4 bytes
  let (optionType, bytes) ← Alpha.decode 2 bytes
  let (caLevel, bytes) ← decodeUInt 2 bytes
  pure ({ instrumentName, symbol, series, expiryDate, strikePrice, optionType, caLevel }, bytes)

@[simp] theorem encode_length (message : SecInfo) : (encode message).length = 30 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : SecInfo) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecInfo) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end SecInfo

/-- St Sec Eligibility Per Mkt: 4 bytes -/
structure StSecEligibilityPerMkt where
  securityEligibilityFlags : BitVec 8
  filler : Alpha 1
  status : BitVec 16
  deriving DecidableEq, Repr

namespace StSecEligibilityPerMkt

def encode (message : StSecEligibilityPerMkt) : List UInt8 :=
  encodeUIntLE 1 message.securityEligibilityFlags
    ++ (Alpha.encode message.filler
    ++ (encodeUInt 2 message.status))

def decode (bytes : List UInt8) : Option (StSecEligibilityPerMkt × List UInt8) := do
  let (securityEligibilityFlags, bytes) ← decodeUIntLE 1 bytes
  let (filler, bytes) ← Alpha.decode 1 bytes
  let (status, bytes) ← decodeUInt 2 bytes
  pure ({ securityEligibilityFlags, filler, status }, bytes)

@[simp] theorem encode_length (message : StSecEligibilityPerMkt) : (encode message).length = 4 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : StSecEligibilityPerMkt) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StSecEligibilityPerMkt) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end StSecEligibilityPerMkt

/-- Security Master Change Message: 258 bytes -/
structure SecurityMasterChangeMessage where
  token : BitVec 32
  secInfo : SecInfo
  permittedToTrade : BitVec 16
  issuedCapital : Alpha 8
  warningQuantity : BitVec 32
  freezeQuantity : BitVec 32
  creditRating : Alpha 12
  stSecEligibilityPerMkt : Exact 4 StSecEligibilityPerMkt
  issueRate : BitVec 16
  issueStartDate : BitVec 32
  interestPaymentDate : BitVec 32
  issueMaturityDate : BitVec 32
  marginPercentage : BitVec 32
  minimumLotQuantity : BitVec 32
  boardLotQuantity : BitVec 32
  tickSize : BitVec 32
  securityName : Alpha 25
  reserved1 : Alpha 1
  listingDate : BitVec 32
  expulsionDate : BitVec 32
  reAdmissionDate : BitVec 32
  recordDate : BitVec 32
  lowPriceRange : BitVec 32
  highPriceRange : BitVec 32
  expiryDate : BitVec 32
  noDeliveryStartDate : BitVec 32
  noDeliveryEndDate : BitVec 32
  stEligibilityIndicators : BitVec 16
  bookClosureStartDate : BitVec 32
  bookClosureEndDate : BitVec 32
  exerciseStartDate : BitVec 32
  exerciseEndDate : BitVec 32
  oldToken : BitVec 32
  assetInstrument : Alpha 6
  assetName : Alpha 10
  assetToken : BitVec 32
  intrinsicValue : BitVec 32
  extrinsicValue : BitVec 32
  stPurpose : BitVec 16
  localUpdateDateTime : BitVec 32
  deleteFlag : DeleteFlag
  remark : Alpha 25
  basePrice : BitVec 32
  deriving DecidableEq, Repr

namespace SecurityMasterChangeMessage

def encode (message : SecurityMasterChangeMessage) : List UInt8 :=
  encodeUInt 4 message.token
    ++ (SecInfo.encode message.secInfo
    ++ (encodeUInt 2 message.permittedToTrade
    ++ (Alpha.encode message.issuedCapital
    ++ (encodeUInt 4 message.warningQuantity
    ++ (encodeUInt 4 message.freezeQuantity
    ++ (Alpha.encode message.creditRating
    ++ (encodeMany StSecEligibilityPerMkt.encode message.stSecEligibilityPerMkt.val
    ++ (encodeUInt 2 message.issueRate
    ++ (encodeUInt 4 message.issueStartDate
    ++ (encodeUInt 4 message.interestPaymentDate
    ++ (encodeUInt 4 message.issueMaturityDate
    ++ (encodeUInt 4 message.marginPercentage
    ++ (encodeUInt 4 message.minimumLotQuantity
    ++ (encodeUInt 4 message.boardLotQuantity
    ++ (encodeUInt 4 message.tickSize
    ++ (Alpha.encode message.securityName
    ++ (Alpha.encode message.reserved1
    ++ (encodeUInt 4 message.listingDate
    ++ (encodeUInt 4 message.expulsionDate
    ++ (encodeUInt 4 message.reAdmissionDate
    ++ (encodeUInt 4 message.recordDate
    ++ (encodeUInt 4 message.lowPriceRange
    ++ (encodeUInt 4 message.highPriceRange
    ++ (encodeUInt 4 message.expiryDate
    ++ (encodeUInt 4 message.noDeliveryStartDate
    ++ (encodeUInt 4 message.noDeliveryEndDate
    ++ (encodeUInt 2 message.stEligibilityIndicators
    ++ (encodeUInt 4 message.bookClosureStartDate
    ++ (encodeUInt 4 message.bookClosureEndDate
    ++ (encodeUInt 4 message.exerciseStartDate
    ++ (encodeUInt 4 message.exerciseEndDate
    ++ (encodeUInt 4 message.oldToken
    ++ (Alpha.encode message.assetInstrument
    ++ (Alpha.encode message.assetName
    ++ (encodeUInt 4 message.assetToken
    ++ (encodeUInt 4 message.intrinsicValue
    ++ (encodeUInt 4 message.extrinsicValue
    ++ (encodeUInt 2 message.stPurpose
    ++ (encodeUInt 4 message.localUpdateDateTime
    ++ (DeleteFlag.encode message.deleteFlag
    ++ (Alpha.encode message.remark
    ++ (encodeUInt 4 message.basePrice))))))))))))))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (SecurityMasterChangeMessage × List UInt8) := do
  let (token, bytes) ← decodeUInt 4 bytes
  let (secInfo, bytes) ← SecInfo.decode bytes
  let (permittedToTrade, bytes) ← decodeUInt 2 bytes
  let (issuedCapital, bytes) ← Alpha.decode 8 bytes
  let (warningQuantity, bytes) ← decodeUInt 4 bytes
  let (freezeQuantity, bytes) ← decodeUInt 4 bytes
  let (creditRating, bytes) ← Alpha.decode 12 bytes
  let (stSecEligibilityPerMkt_, bytes) ← decodeMany StSecEligibilityPerMkt.decode 4 bytes
  let (issueRate, bytes) ← decodeUInt 2 bytes
  let (issueStartDate, bytes) ← decodeUInt 4 bytes
  let (interestPaymentDate, bytes) ← decodeUInt 4 bytes
  let (issueMaturityDate, bytes) ← decodeUInt 4 bytes
  let (marginPercentage, bytes) ← decodeUInt 4 bytes
  let (minimumLotQuantity, bytes) ← decodeUInt 4 bytes
  let (boardLotQuantity, bytes) ← decodeUInt 4 bytes
  let (tickSize, bytes) ← decodeUInt 4 bytes
  let (securityName, bytes) ← Alpha.decode 25 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (listingDate, bytes) ← decodeUInt 4 bytes
  let (expulsionDate, bytes) ← decodeUInt 4 bytes
  let (reAdmissionDate, bytes) ← decodeUInt 4 bytes
  let (recordDate, bytes) ← decodeUInt 4 bytes
  let (lowPriceRange, bytes) ← decodeUInt 4 bytes
  let (highPriceRange, bytes) ← decodeUInt 4 bytes
  let (expiryDate, bytes) ← decodeUInt 4 bytes
  let (noDeliveryStartDate, bytes) ← decodeUInt 4 bytes
  let (noDeliveryEndDate, bytes) ← decodeUInt 4 bytes
  let (stEligibilityIndicators, bytes) ← decodeUInt 2 bytes
  let (bookClosureStartDate, bytes) ← decodeUInt 4 bytes
  let (bookClosureEndDate, bytes) ← decodeUInt 4 bytes
  let (exerciseStartDate, bytes) ← decodeUInt 4 bytes
  let (exerciseEndDate, bytes) ← decodeUInt 4 bytes
  let (oldToken, bytes) ← decodeUInt 4 bytes
  let (assetInstrument, bytes) ← Alpha.decode 6 bytes
  let (assetName, bytes) ← Alpha.decode 10 bytes
  let (assetToken, bytes) ← decodeUInt 4 bytes
  let (intrinsicValue, bytes) ← decodeUInt 4 bytes
  let (extrinsicValue, bytes) ← decodeUInt 4 bytes
  let (stPurpose, bytes) ← decodeUInt 2 bytes
  let (localUpdateDateTime, bytes) ← decodeUInt 4 bytes
  let (deleteFlag, bytes) ← DeleteFlag.decode bytes
  let (remark, bytes) ← Alpha.decode 25 bytes
  let (basePrice, bytes) ← decodeUInt 4 bytes
  if fits_stSecEligibilityPerMkt : stSecEligibilityPerMkt_.length = 4 then
    pure ({ token, secInfo, permittedToTrade, issuedCapital, warningQuantity, freezeQuantity, creditRating, stSecEligibilityPerMkt := ⟨stSecEligibilityPerMkt_, fits_stSecEligibilityPerMkt⟩, issueRate, issueStartDate, interestPaymentDate, issueMaturityDate, marginPercentage, minimumLotQuantity, boardLotQuantity, tickSize, securityName, reserved1, listingDate, expulsionDate, reAdmissionDate, recordDate, lowPriceRange, highPriceRange, expiryDate, noDeliveryStartDate, noDeliveryEndDate, stEligibilityIndicators, bookClosureStartDate, bookClosureEndDate, exerciseStartDate, exerciseEndDate, oldToken, assetInstrument, assetName, assetToken, intrinsicValue, extrinsicValue, stPurpose, localUpdateDateTime, deleteFlag, remark, basePrice }, bytes)
  else none

@[simp] theorem encode_length (message : SecurityMasterChangeMessage) : (encode message).length = 258 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, SecInfo.encode_length, Alpha.encode_length, encodeMany_length_const StSecEligibilityPerMkt.encode 4 StSecEligibilityPerMkt.encode_length, message.stSecEligibilityPerMkt.length_eq, DeleteFlag.encode_length]

theorem encode_length_pos (message : SecurityMasterChangeMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : SecurityMasterChangeMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, SecInfo.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeMany_exact 4 StSecEligibilityPerMkt.encode StSecEligibilityPerMkt.decode StSecEligibilityPerMkt.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, DeleteFlag.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [dite_eq_left message.stSecEligibilityPerMkt.length_eq]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : SecurityMasterChangeMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end SecurityMasterChangeMessage

/-- Participant Master Change Message: 43 bytes -/
structure ParticipantMasterChangeMessage where
  participantId : Alpha 12
  participantName : Alpha 25
  participantStatus : ParticipantStatus
  participantUpdateDateTime : BitVec 32
  deleteFlag : DeleteFlag
  deriving DecidableEq, Repr

namespace ParticipantMasterChangeMessage

def encode (message : ParticipantMasterChangeMessage) : List UInt8 :=
  Alpha.encode message.participantId
    ++ (Alpha.encode message.participantName
    ++ (ParticipantStatus.encode message.participantStatus
    ++ (encodeUInt 4 message.participantUpdateDateTime
    ++ (DeleteFlag.encode message.deleteFlag))))

def decode (bytes : List UInt8) : Option (ParticipantMasterChangeMessage × List UInt8) := do
  let (participantId, bytes) ← Alpha.decode 12 bytes
  let (participantName, bytes) ← Alpha.decode 25 bytes
  let (participantStatus, bytes) ← ParticipantStatus.decode bytes
  let (participantUpdateDateTime, bytes) ← decodeUInt 4 bytes
  let (deleteFlag, bytes) ← DeleteFlag.decode bytes
  pure ({ participantId, participantName, participantStatus, participantUpdateDateTime, deleteFlag }, bytes)

@[simp] theorem encode_length (message : ParticipantMasterChangeMessage) : (encode message).length = 43 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, ParticipantStatus.encode_length, encodeUInt_length, DeleteFlag.encode_length]

theorem encode_length_pos (message : ParticipantMasterChangeMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ParticipantMasterChangeMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ParticipantStatus.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [DeleteFlag.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : ParticipantMasterChangeMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end ParticipantMasterChangeMessage

/-- St Sec Status Per Market: 2 bytes -/
structure StSecStatusPerMarket where
  status : BitVec 16
  deriving DecidableEq, Repr

namespace StSecStatusPerMarket

def encode (message : StSecStatusPerMarket) : List UInt8 :=
  encodeUInt 2 message.status

def decode (bytes : List UInt8) : Option (StSecStatusPerMarket × List UInt8) := do
  let (status, bytes) ← decodeUInt 2 bytes
  pure ({ status }, bytes)

@[simp] theorem encode_length (message : StSecStatusPerMarket) : (encode message).length = 2 := by
  unfold encode
  simp only [encodeUInt_length]

theorem encode_length_pos (message : StSecStatusPerMarket) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : StSecStatusPerMarket) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end StSecStatusPerMarket

/-- Token And Eligibility: 12 bytes -/
structure TokenAndEligibility where
  token : BitVec 32
  stSecStatusPerMarket : Exact 4 StSecStatusPerMarket
  deriving DecidableEq, Repr

namespace TokenAndEligibility

def encode (message : TokenAndEligibility) : List UInt8 :=
  encodeUInt 4 message.token
    ++ (encodeMany StSecStatusPerMarket.encode message.stSecStatusPerMarket.val)

def decode (bytes : List UInt8) : Option (TokenAndEligibility × List UInt8) := do
  let (token, bytes) ← decodeUInt 4 bytes
  let (stSecStatusPerMarket_, bytes) ← decodeMany StSecStatusPerMarket.decode 4 bytes
  if fits_stSecStatusPerMarket : stSecStatusPerMarket_.length = 4 then
    pure ({ token, stSecStatusPerMarket := ⟨stSecStatusPerMarket_, fits_stSecStatusPerMarket⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : TokenAndEligibility) : (encode message).length = 12 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const StSecStatusPerMarket.encode 2 StSecStatusPerMarket.encode_length, message.stSecStatusPerMarket.length_eq]

theorem encode_length_pos (message : TokenAndEligibility) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TokenAndEligibility) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 4 StSecStatusPerMarket.encode StSecStatusPerMarket.decode StSecStatusPerMarket.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.stSecStatusPerMarket.length_eq]
  rfl

end TokenAndEligibility

/-- Security Status Change Message: 422 bytes -/
structure SecurityStatusChangeMessage where
  numberOfRecords : BitVec 16
  tokenAndEligibility : Exact 35 TokenAndEligibility
  deriving DecidableEq, Repr

namespace SecurityStatusChangeMessage

def encode (message : SecurityStatusChangeMessage) : List UInt8 :=
  encodeUInt 2 message.numberOfRecords
    ++ (encodeMany TokenAndEligibility.encode message.tokenAndEligibility.val)

def decode (bytes : List UInt8) : Option (SecurityStatusChangeMessage × List UInt8) := do
  let (numberOfRecords, bytes) ← decodeUInt 2 bytes
  let (tokenAndEligibility_, bytes) ← decodeMany TokenAndEligibility.decode 35 bytes
  if fits_tokenAndEligibility : tokenAndEligibility_.length = 35 then
    pure ({ numberOfRecords, tokenAndEligibility := ⟨tokenAndEligibility_, fits_tokenAndEligibility⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : SecurityStatusChangeMessage) : (encode message).length = 422 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const TokenAndEligibility.encode 12 TokenAndEligibility.encode_length, message.tokenAndEligibility.length_eq]

theorem encode_length_pos (message : SecurityStatusChangeMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityStatusChangeMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 35 TokenAndEligibility.encode TokenAndEligibility.decode TokenAndEligibility.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.tokenAndEligibility.length_eq]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : SecurityStatusChangeMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end SecurityStatusChangeMessage

/-- Instrument Master Change Message: 38 bytes -/
structure InstrumentMasterChangeMessage where
  instrumentId : BitVec 16
  instrumentName : Alpha 6
  instrumentDescription : Alpha 25
  instrumentUpdateTime : BitVec 32
  deleteFlag : DeleteFlag
  deriving DecidableEq, Repr

namespace InstrumentMasterChangeMessage

def encode (message : InstrumentMasterChangeMessage) : List UInt8 :=
  encodeUInt 2 message.instrumentId
    ++ (Alpha.encode message.instrumentName
    ++ (Alpha.encode message.instrumentDescription
    ++ (encodeUInt 4 message.instrumentUpdateTime
    ++ (DeleteFlag.encode message.deleteFlag))))

def decode (bytes : List UInt8) : Option (InstrumentMasterChangeMessage × List UInt8) := do
  let (instrumentId, bytes) ← decodeUInt 2 bytes
  let (instrumentName, bytes) ← Alpha.decode 6 bytes
  let (instrumentDescription, bytes) ← Alpha.decode 25 bytes
  let (instrumentUpdateTime, bytes) ← decodeUInt 4 bytes
  let (deleteFlag, bytes) ← DeleteFlag.decode bytes
  pure ({ instrumentId, instrumentName, instrumentDescription, instrumentUpdateTime, deleteFlag }, bytes)

@[simp] theorem encode_length (message : InstrumentMasterChangeMessage) : (encode message).length = 38 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length, DeleteFlag.encode_length]

theorem encode_length_pos (message : InstrumentMasterChangeMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : InstrumentMasterChangeMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [DeleteFlag.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : InstrumentMasterChangeMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end InstrumentMasterChangeMessage

/-- Download Index Details: 24 bytes -/
structure DownloadIndexDetails where
  indexName : Alpha 15
  token : BitVec 32
  lastUpdateDateTime : BitVec 32
  reserved1 : Alpha 1
  deriving DecidableEq, Repr

namespace DownloadIndexDetails

def encode (message : DownloadIndexDetails) : List UInt8 :=
  Alpha.encode message.indexName
    ++ (encodeUInt 4 message.token
    ++ (encodeUInt 4 message.lastUpdateDateTime
    ++ (Alpha.encode message.reserved1)))

def decode (bytes : List UInt8) : Option (DownloadIndexDetails × List UInt8) := do
  let (indexName, bytes) ← Alpha.decode 15 bytes
  let (token, bytes) ← decodeUInt 4 bytes
  let (lastUpdateDateTime, bytes) ← decodeUInt 4 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  pure ({ indexName, token, lastUpdateDateTime, reserved1 }, bytes)

@[simp] theorem encode_length (message : DownloadIndexDetails) : (encode message).length = 24 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : DownloadIndexDetails) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : DownloadIndexDetails) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end DownloadIndexDetails

/-- Download Index: 410 bytes -/
structure DownloadIndex where
  noOfRecords : BitVec 16
  downloadIndexDetails : Exact 17 DownloadIndexDetails
  deriving DecidableEq, Repr

namespace DownloadIndex

def encode (message : DownloadIndex) : List UInt8 :=
  encodeUInt 2 message.noOfRecords
    ++ (encodeMany DownloadIndexDetails.encode message.downloadIndexDetails.val)

def decode (bytes : List UInt8) : Option (DownloadIndex × List UInt8) := do
  let (noOfRecords, bytes) ← decodeUInt 2 bytes
  let (downloadIndexDetails_, bytes) ← decodeMany DownloadIndexDetails.decode 17 bytes
  if fits_downloadIndexDetails : downloadIndexDetails_.length = 17 then
    pure ({ noOfRecords, downloadIndexDetails := ⟨downloadIndexDetails_, fits_downloadIndexDetails⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : DownloadIndex) : (encode message).length = 410 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const DownloadIndexDetails.encode 24 DownloadIndexDetails.encode_length, message.downloadIndexDetails.length_eq]

theorem encode_length_pos (message : DownloadIndex) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : DownloadIndex) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 17 DownloadIndexDetails.encode DownloadIndexDetails.decode DownloadIndexDetails.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.downloadIndexDetails.length_eq]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : DownloadIndex) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end DownloadIndex

/-- Bcast Index Map Details: 41 bytes -/
structure BcastIndexMapDetails where
  bcastName : Alpha 26
  changedName : Alpha 10
  deleteFlag : DeleteFlag
  lastUpdateDateTime : BitVec 32
  deriving DecidableEq, Repr

namespace BcastIndexMapDetails

def encode (message : BcastIndexMapDetails) : List UInt8 :=
  Alpha.encode message.bcastName
    ++ (Alpha.encode message.changedName
    ++ (DeleteFlag.encode message.deleteFlag
    ++ (encodeUInt 4 message.lastUpdateDateTime)))

def decode (bytes : List UInt8) : Option (BcastIndexMapDetails × List UInt8) := do
  let (bcastName, bytes) ← Alpha.decode 26 bytes
  let (changedName, bytes) ← Alpha.decode 10 bytes
  let (deleteFlag, bytes) ← DeleteFlag.decode bytes
  let (lastUpdateDateTime, bytes) ← decodeUInt 4 bytes
  pure ({ bcastName, changedName, deleteFlag, lastUpdateDateTime }, bytes)

@[simp] theorem encode_length (message : BcastIndexMapDetails) : (encode message).length = 41 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, DeleteFlag.encode_length, encodeUInt_length]

theorem encode_length_pos (message : BcastIndexMapDetails) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : BcastIndexMapDetails) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, DeleteFlag.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end BcastIndexMapDetails

/-- Download Index Map: 412 bytes -/
structure DownloadIndexMap where
  noOfRecords : BitVec 16
  bcastIndexMapDetails : Exact 10 BcastIndexMapDetails
  deriving DecidableEq, Repr

namespace DownloadIndexMap

def encode (message : DownloadIndexMap) : List UInt8 :=
  encodeUInt 2 message.noOfRecords
    ++ (encodeMany BcastIndexMapDetails.encode message.bcastIndexMapDetails.val)

def decode (bytes : List UInt8) : Option (DownloadIndexMap × List UInt8) := do
  let (noOfRecords, bytes) ← decodeUInt 2 bytes
  let (bcastIndexMapDetails_, bytes) ← decodeMany BcastIndexMapDetails.decode 10 bytes
  if fits_bcastIndexMapDetails : bcastIndexMapDetails_.length = 10 then
    pure ({ noOfRecords, bcastIndexMapDetails := ⟨bcastIndexMapDetails_, fits_bcastIndexMapDetails⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : DownloadIndexMap) : (encode message).length = 412 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const BcastIndexMapDetails.encode 41 BcastIndexMapDetails.encode_length, message.bcastIndexMapDetails.length_eq]

theorem encode_length_pos (message : DownloadIndexMap) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : DownloadIndexMap) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 10 BcastIndexMapDetails.encode BcastIndexMapDetails.decode BcastIndexMapDetails.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.bcastIndexMapDetails.length_eq]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : DownloadIndexMap) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end DownloadIndexMap

/-- Local Database Record Bytes -/
structure LocalDatabaseRecordBytes where
  dataPayload : Capped 65495
  deriving DecidableEq, Repr

namespace LocalDatabaseRecordBytes

def encode (message : LocalDatabaseRecordBytes) : List UInt8 :=
  message.dataPayload.val

def decode (bytes : List UInt8) : Option LocalDatabaseRecordBytes := do
  let dataPayload_ := bytes
  if fits_dataPayload : dataPayload_.length ≤ 65495 then
    pure { dataPayload := ⟨dataPayload_, fits_dataPayload⟩ }
  else none

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : LocalDatabaseRecordBytes) : (encode message).length ≤ 65495 := by
  have bound_dataPayload := message.dataPayload.length_le
  unfold encode
  omega

theorem decode_encode (message : LocalDatabaseRecordBytes) : decode (encode message) = some message := by
  unfold decode encode
  rw [dite_eq_left message.dataPayload.length_le]
  rfl

end LocalDatabaseRecordBytes

/-- Any Local Database Record, selected by Inner Transaction Code -/
inductive LocalDatabaseRecord where
  | securityMasterChangeMessage (message : SecurityMasterChangeMessage) -- 7305
  | participantMasterChangeMessage (message : ParticipantMasterChangeMessage) -- 7306
  | securityStatusChangeMessage (message : SecurityStatusChangeMessage) -- 7320
  | instrumentMasterChangeMessage (message : InstrumentMasterChangeMessage) -- 7324
  | downloadIndex (message : DownloadIndex) -- 7325
  | downloadIndexMap (message : DownloadIndexMap) -- 7326
  | localDatabaseRecordBytes (tag : { v : BitVec 16 // v ≠ 7305 ∧ v ≠ 7306 ∧ v ≠ 7320 ∧ v ≠ 7324 ∧ v ≠ 7325 ∧ v ≠ 7326 }) (message : LocalDatabaseRecordBytes) -- any other value: the bytes it states
  deriving DecidableEq, Repr

namespace LocalDatabaseRecord

/-- The Inner Transaction Code each message is sent under -/
def tag : LocalDatabaseRecord → BitVec 16
  | .securityMasterChangeMessage _ => 7305
  | .participantMasterChangeMessage _ => 7306
  | .securityStatusChangeMessage _ => 7320
  | .instrumentMasterChangeMessage _ => 7324
  | .downloadIndex _ => 7325
  | .downloadIndexMap _ => 7326
  | .localDatabaseRecordBytes tag _ => tag.val

def encode : LocalDatabaseRecord → List UInt8
  | .securityMasterChangeMessage message => SecurityMasterChangeMessage.encode message
  | .participantMasterChangeMessage message => ParticipantMasterChangeMessage.encode message
  | .securityStatusChangeMessage message => SecurityStatusChangeMessage.encode message
  | .instrumentMasterChangeMessage message => InstrumentMasterChangeMessage.encode message
  | .downloadIndex message => DownloadIndex.encode message
  | .downloadIndexMap message => DownloadIndexMap.encode message
  | .localDatabaseRecordBytes _ message => LocalDatabaseRecordBytes.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : LocalDatabaseRecord) : (encode message).length ≤ 65495 := by
  cases message with
  | securityMasterChangeMessage inner =>
    simp only [encode, SecurityMasterChangeMessage.encode_length]
    omega
  | participantMasterChangeMessage inner =>
    simp only [encode, ParticipantMasterChangeMessage.encode_length]
    omega
  | securityStatusChangeMessage inner =>
    simp only [encode, SecurityStatusChangeMessage.encode_length]
    omega
  | instrumentMasterChangeMessage inner =>
    simp only [encode, InstrumentMasterChangeMessage.encode_length]
    omega
  | downloadIndex inner =>
    simp only [encode, DownloadIndex.encode_length]
    omega
  | downloadIndexMap inner =>
    simp only [encode, DownloadIndexMap.encode_length]
    omega
  | localDatabaseRecordBytes _ inner =>
    have bound_inner := LocalDatabaseRecordBytes.encode_length_le inner
    simp only [encode]
    omega

/-- Decoded from the whole of the frame: a message that reads to its end takes it all, any other must leave nothing -/
def decode (tag : BitVec 16) (bytes : List UInt8) : Option LocalDatabaseRecord :=
  if h0 : tag = 7305 then (SecurityMasterChangeMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.securityMasterChangeMessage message) else none
  else if h1 : tag = 7306 then (ParticipantMasterChangeMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.participantMasterChangeMessage message) else none
  else if h2 : tag = 7320 then (SecurityStatusChangeMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.securityStatusChangeMessage message) else none
  else if h3 : tag = 7324 then (InstrumentMasterChangeMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.instrumentMasterChangeMessage message) else none
  else if h4 : tag = 7325 then (DownloadIndex.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.downloadIndex message) else none
  else if h5 : tag = 7326 then (DownloadIndexMap.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.downloadIndexMap message) else none
  else (LocalDatabaseRecordBytes.decode bytes).map fun message => .localDatabaseRecordBytes ⟨tag, h0, h1, h2, h3, h4, h5⟩ message

theorem decode_encode (message : LocalDatabaseRecord) :
    decode (tag message) (encode message) = some message := by
  cases message with
  | securityMasterChangeMessage message => simp [decode, encode, tag, SecurityMasterChangeMessage.decode_encode_nil]
  | participantMasterChangeMessage message => simp [decode, encode, tag, ParticipantMasterChangeMessage.decode_encode_nil]
  | securityStatusChangeMessage message => simp [decode, encode, tag, SecurityStatusChangeMessage.decode_encode_nil]
  | instrumentMasterChangeMessage message => simp [decode, encode, tag, InstrumentMasterChangeMessage.decode_encode_nil]
  | downloadIndex message => simp [decode, encode, tag, DownloadIndex.decode_encode_nil]
  | downloadIndexMap message => simp [decode, encode, tag, DownloadIndexMap.decode_encode_nil]
  | localDatabaseRecordBytes t message =>
    obtain ⟨v, h0, h1, h2, h3, h4, h5⟩ := t
    simp only [tag, encode, decode, h0, h1, h2, h3, h4, h5, reduceDIte, LocalDatabaseRecordBytes.decode_encode, Option.map_some]

end LocalDatabaseRecord

/-- Update Local Database Data Message -/
structure UpdateLocalDatabaseDataMessage where
  innerTraderId : BitVec 32
  innerLogTime : BitVec 32
  innerAlphaChar : Alpha 2
  innerErrorCode : BitVec 16
  innerTimestamp : BitVec 64
  innerTimeStamp1 : BitVec 64
  innerTimeStamp2 : BitVec 64
  innerMessageLength : BitVec 16
  localDatabaseRecord : LocalDatabaseRecord
  deriving DecidableEq, Repr

namespace UpdateLocalDatabaseDataMessage

def encode (message : UpdateLocalDatabaseDataMessage) : List UInt8 :=
  encodeUIntLE 4 message.innerTraderId
    ++ (encodeUInt 4 message.innerLogTime
    ++ (Alpha.encode message.innerAlphaChar
    ++ (encodeUInt 2 (LocalDatabaseRecord.tag message.localDatabaseRecord)
    ++ (encodeUInt 2 message.innerErrorCode
    ++ (encodeUInt 8 message.innerTimestamp
    ++ (encodeUInt 8 message.innerTimeStamp1
    ++ (encodeUInt 8 message.innerTimeStamp2
    ++ (encodeUInt 2 message.innerMessageLength
    ++ (LocalDatabaseRecord.encode message.localDatabaseRecord)))))))))

def decode (bytes : List UInt8) : Option UpdateLocalDatabaseDataMessage := do
  let (innerTraderId, bytes) ← decodeUIntLE 4 bytes
  let (innerLogTime, bytes) ← decodeUInt 4 bytes
  let (innerAlphaChar, bytes) ← Alpha.decode 2 bytes
  let (innerTransactionCode, bytes) ← decodeUInt 2 bytes
  let (innerErrorCode, bytes) ← decodeUInt 2 bytes
  let (innerTimestamp, bytes) ← decodeUInt 8 bytes
  let (innerTimeStamp1, bytes) ← decodeUInt 8 bytes
  let (innerTimeStamp2, bytes) ← decodeUInt 8 bytes
  let (innerMessageLength, bytes) ← decodeUInt 2 bytes
  let localDatabaseRecord ← LocalDatabaseRecord.decode innerTransactionCode bytes
  pure { innerTraderId, innerLogTime, innerAlphaChar, innerErrorCode, innerTimestamp, innerTimeStamp1, innerTimeStamp2, innerMessageLength, localDatabaseRecord }

theorem encode_length_pos (message : UpdateLocalDatabaseDataMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : UpdateLocalDatabaseDataMessage) : (encode message).length ≤ 65535 := by
  unfold encode
  cases message.localDatabaseRecord with
  | securityMasterChangeMessage inner =>
    simp only [LocalDatabaseRecord.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, SecurityMasterChangeMessage.encode_length]
    omega
  | participantMasterChangeMessage inner =>
    simp only [LocalDatabaseRecord.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, ParticipantMasterChangeMessage.encode_length]
    omega
  | securityStatusChangeMessage inner =>
    simp only [LocalDatabaseRecord.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, SecurityStatusChangeMessage.encode_length]
    omega
  | instrumentMasterChangeMessage inner =>
    simp only [LocalDatabaseRecord.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, InstrumentMasterChangeMessage.encode_length]
    omega
  | downloadIndex inner =>
    simp only [LocalDatabaseRecord.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, DownloadIndex.encode_length]
    omega
  | downloadIndexMap inner =>
    simp only [LocalDatabaseRecord.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, DownloadIndexMap.encode_length]
    omega
  | localDatabaseRecordBytes _ inner =>
    have bound_inner := LocalDatabaseRecordBytes.encode_length_le inner
    simp only [LocalDatabaseRecord.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]
    omega

theorem decode_encode (message : UpdateLocalDatabaseDataMessage) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [LocalDatabaseRecord.decode_encode, some_bind]
  rfl

end UpdateLocalDatabaseDataMessage

/-- Header Record Message: 0 bytes -/
structure HeaderRecordMessage where
  deriving DecidableEq, Repr

namespace HeaderRecordMessage

def encode (_ : HeaderRecordMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (HeaderRecordMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : HeaderRecordMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : HeaderRecordMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : HeaderRecordMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end HeaderRecordMessage

/-- Broadcast Journal Vct Message: 279 bytes -/
structure BroadcastJournalVctMessage where
  branchNumber : BitVec 16
  brokerNumber : Alpha 5
  actionCode : Alpha 3
  stBcastDestination : BitVec 16
  reserved26 : Alpha 26
  broadCastMessageLength : BitVec 16
  broadCastMessage : Alpha 239
  deriving DecidableEq, Repr

namespace BroadcastJournalVctMessage

def encode (message : BroadcastJournalVctMessage) : List UInt8 :=
  encodeUInt 2 message.branchNumber
    ++ (Alpha.encode message.brokerNumber
    ++ (Alpha.encode message.actionCode
    ++ (encodeUInt 2 message.stBcastDestination
    ++ (Alpha.encode message.reserved26
    ++ (encodeUInt 2 message.broadCastMessageLength
    ++ (Alpha.encode message.broadCastMessage))))))

def decode (bytes : List UInt8) : Option (BroadcastJournalVctMessage × List UInt8) := do
  let (branchNumber, bytes) ← decodeUInt 2 bytes
  let (brokerNumber, bytes) ← Alpha.decode 5 bytes
  let (actionCode, bytes) ← Alpha.decode 3 bytes
  let (stBcastDestination, bytes) ← decodeUInt 2 bytes
  let (reserved26, bytes) ← Alpha.decode 26 bytes
  let (broadCastMessageLength, bytes) ← decodeUInt 2 bytes
  let (broadCastMessage, bytes) ← Alpha.decode 239 bytes
  pure ({ branchNumber, brokerNumber, actionCode, stBcastDestination, reserved26, broadCastMessageLength, broadCastMessage }, bytes)

@[simp] theorem encode_length (message : BroadcastJournalVctMessage) : (encode message).length = 279 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : BroadcastJournalVctMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : BroadcastJournalVctMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : BroadcastJournalVctMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end BroadcastJournalVctMessage

/-- Market Status Body: 279 bytes -/
structure MarketStatusBody where
  token : BitVec 32
  secInfo : SecInfo
  marketType : BitVec 16
  stBcastDestination : BitVec 16
  broadCastMessageLength : BitVec 16
  broadCastMessage : Alpha 239
  deriving DecidableEq, Repr

namespace MarketStatusBody

def encode (message : MarketStatusBody) : List UInt8 :=
  encodeUInt 4 message.token
    ++ (SecInfo.encode message.secInfo
    ++ (encodeUInt 2 message.marketType
    ++ (encodeUInt 2 message.stBcastDestination
    ++ (encodeUInt 2 message.broadCastMessageLength
    ++ (Alpha.encode message.broadCastMessage)))))

def decode (bytes : List UInt8) : Option (MarketStatusBody × List UInt8) := do
  let (token, bytes) ← decodeUInt 4 bytes
  let (secInfo, bytes) ← SecInfo.decode bytes
  let (marketType, bytes) ← decodeUInt 2 bytes
  let (stBcastDestination, bytes) ← decodeUInt 2 bytes
  let (broadCastMessageLength, bytes) ← decodeUInt 2 bytes
  let (broadCastMessage, bytes) ← Alpha.decode 239 bytes
  pure ({ token, secInfo, marketType, stBcastDestination, broadCastMessageLength, broadCastMessage }, bytes)

@[simp] theorem encode_length (message : MarketStatusBody) : (encode message).length = 279 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, SecInfo.encode_length, Alpha.encode_length]

theorem encode_length_pos (message : MarketStatusBody) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketStatusBody) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, SecInfo.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : MarketStatusBody) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end MarketStatusBody

/-- Reference Price Contract: 30 bytes -/
structure ReferencePriceContract where
  referencePriceInstrumentName : Alpha 6
  referencePriceSymbol : Alpha 10
  referencePriceSeries : Alpha 2
  referencePriceExpiryDate : BitVec 32
  referencePriceStrikePrice : BitVec 32
  referencePriceOptionType : Alpha 2
  referencePriceCaLevel : BitVec 16
  deriving DecidableEq, Repr

namespace ReferencePriceContract

def encode (message : ReferencePriceContract) : List UInt8 :=
  Alpha.encode message.referencePriceInstrumentName
    ++ (Alpha.encode message.referencePriceSymbol
    ++ (Alpha.encode message.referencePriceSeries
    ++ (encodeUIntLE 4 message.referencePriceExpiryDate
    ++ (encodeUIntLE 4 message.referencePriceStrikePrice
    ++ (Alpha.encode message.referencePriceOptionType
    ++ (encodeUIntLE 2 message.referencePriceCaLevel))))))

def decode (bytes : List UInt8) : Option (ReferencePriceContract × List UInt8) := do
  let (referencePriceInstrumentName, bytes) ← Alpha.decode 6 bytes
  let (referencePriceSymbol, bytes) ← Alpha.decode 10 bytes
  let (referencePriceSeries, bytes) ← Alpha.decode 2 bytes
  let (referencePriceExpiryDate, bytes) ← decodeUIntLE 4 bytes
  let (referencePriceStrikePrice, bytes) ← decodeUIntLE 4 bytes
  let (referencePriceOptionType, bytes) ← Alpha.decode 2 bytes
  let (referencePriceCaLevel, bytes) ← decodeUIntLE 2 bytes
  pure ({ referencePriceInstrumentName, referencePriceSymbol, referencePriceSeries, referencePriceExpiryDate, referencePriceStrikePrice, referencePriceOptionType, referencePriceCaLevel }, bytes)

@[simp] theorem encode_length (message : ReferencePriceContract) : (encode message).length = 30 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : ReferencePriceContract) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ReferencePriceContract) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ReferencePriceContract

/-- Reference Price Record: 38 bytes -/
structure ReferencePriceRecord where
  referencePriceContract : ReferencePriceContract
  referencePriceToken : BitVec 32
  referencePriceAmount : BitVec 32
  deriving DecidableEq, Repr

namespace ReferencePriceRecord

def encode (message : ReferencePriceRecord) : List UInt8 :=
  ReferencePriceContract.encode message.referencePriceContract
    ++ (encodeUIntLE 4 message.referencePriceToken
    ++ (encodeUIntLE 4 message.referencePriceAmount))

def decode (bytes : List UInt8) : Option (ReferencePriceRecord × List UInt8) := do
  let (referencePriceContract, bytes) ← ReferencePriceContract.decode bytes
  let (referencePriceToken, bytes) ← decodeUIntLE 4 bytes
  let (referencePriceAmount, bytes) ← decodeUIntLE 4 bytes
  pure ({ referencePriceContract, referencePriceToken, referencePriceAmount }, bytes)

@[simp] theorem encode_length (message : ReferencePriceRecord) : (encode message).length = 38 := by
  unfold encode
  simp only [List.length_append, ReferencePriceContract.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : ReferencePriceRecord) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ReferencePriceRecord) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, ReferencePriceContract.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ReferencePriceRecord

/-- Download Reference Price -/
structure DownloadReferencePrice where
  referencePriceRecord : Bounded 2 ReferencePriceRecord
  deriving DecidableEq, Repr

namespace DownloadReferencePrice

def encode (message : DownloadReferencePrice) : List UInt8 :=
  encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.referencePriceRecord.val.length)
    ++ (encodeMany ReferencePriceRecord.encode message.referencePriceRecord.val)

def decode (bytes : List UInt8) : Option (DownloadReferencePrice × List UInt8) := do
  let (referencePriceRecords, bytes) ← decodeUIntLE 2 bytes
  let (referencePriceRecord_, bytes) ← decodeMany ReferencePriceRecord.decode referencePriceRecords.toNat bytes
  if fits_referencePriceRecord : referencePriceRecord_.length < 256 ^ 2 then
    pure ({ referencePriceRecord := ⟨referencePriceRecord_, fits_referencePriceRecord⟩ }, bytes)
  else none

theorem encode_length_pos (message : DownloadReferencePrice) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : DownloadReferencePrice) : (encode message).length ≤ 2490332 := by
  have bound_referencePriceRecord := message.referencePriceRecord.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const ReferencePriceRecord.encode 38 ReferencePriceRecord.encode_length]
  omega

@[simp] theorem decode_encode (message : DownloadReferencePrice) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 ReferencePriceRecord.encode ReferencePriceRecord.decode ReferencePriceRecord.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.referencePriceRecord.length_lt]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : DownloadReferencePrice) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end DownloadReferencePrice

/-- Download Logon Record -/
structure DownloadLogonRecord where
  downloadUserId : BitVec 32
  downloadLogonPayload : Capped 65495
  deriving DecidableEq, Repr

namespace DownloadLogonRecord

def encode (message : DownloadLogonRecord) : List UInt8 :=
  encodeUIntLE 4 message.downloadUserId
    ++ (message.downloadLogonPayload.val)

def decode (bytes : List UInt8) : Option DownloadLogonRecord := do
  let (downloadUserId, bytes) ← decodeUIntLE 4 bytes
  let downloadLogonPayload_ := bytes
  if fits_downloadLogonPayload : downloadLogonPayload_.length ≤ 65495 then
    pure { downloadUserId, downloadLogonPayload := ⟨downloadLogonPayload_, fits_downloadLogonPayload⟩ }
  else none

theorem encode_length_pos (message : DownloadLogonRecord) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : DownloadLogonRecord) : (encode message).length ≤ 65499 := by
  have bound_downloadLogonPayload := message.downloadLogonPayload.length_le
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]
  omega

theorem decode_encode (message : DownloadLogonRecord) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [dite_eq_left message.downloadLogonPayload.length_le]
  rfl

end DownloadLogonRecord

/-- Download Record Bytes -/
structure DownloadRecordBytes where
  downloadPayload : Capped 65495
  deriving DecidableEq, Repr

namespace DownloadRecordBytes

def encode (message : DownloadRecordBytes) : List UInt8 :=
  message.downloadPayload.val

def decode (bytes : List UInt8) : Option DownloadRecordBytes := do
  let downloadPayload_ := bytes
  if fits_downloadPayload : downloadPayload_.length ≤ 65495 then
    pure { downloadPayload := ⟨downloadPayload_, fits_downloadPayload⟩ }
  else none

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : DownloadRecordBytes) : (encode message).length ≤ 65495 := by
  have bound_downloadPayload := message.downloadPayload.length_le
  unfold encode
  omega

theorem decode_encode (message : DownloadRecordBytes) : decode (encode message) = some message := by
  unfold decode encode
  rw [dite_eq_left message.downloadPayload.length_le]
  rfl

end DownloadRecordBytes

/-- Any Download Record, selected by Inner Transaction Code -/
inductive DownloadRecord where
  | broadcastJournalVctMessage (message : BroadcastJournalVctMessage) -- 6501
  | marketStatusBody (message : MarketStatusBody) -- 6511
  | marketStatusBody6521 (message : MarketStatusBody) -- 6521
  | marketStatusBody6531 (message : MarketStatusBody) -- 6531
  | marketStatusBody6571 (message : MarketStatusBody) -- 6571
  | downloadReferencePrice (message : DownloadReferencePrice) -- 7338
  | downloadLogonRecord (message : DownloadLogonRecord) -- 2301
  | downloadLogonRecord2321 (message : DownloadLogonRecord) -- 2321
  | downloadRecordBytes (tag : { v : BitVec 16 // v ≠ 6501 ∧ v ≠ 6511 ∧ v ≠ 6521 ∧ v ≠ 6531 ∧ v ≠ 6571 ∧ v ≠ 7338 ∧ v ≠ 2301 ∧ v ≠ 2321 }) (message : DownloadRecordBytes) -- any other value: the bytes it states
  deriving DecidableEq, Repr

namespace DownloadRecord

/-- The Inner Transaction Code each message is sent under -/
def tag : DownloadRecord → BitVec 16
  | .broadcastJournalVctMessage _ => 6501
  | .marketStatusBody _ => 6511
  | .marketStatusBody6521 _ => 6521
  | .marketStatusBody6531 _ => 6531
  | .marketStatusBody6571 _ => 6571
  | .downloadReferencePrice _ => 7338
  | .downloadLogonRecord _ => 2301
  | .downloadLogonRecord2321 _ => 2321
  | .downloadRecordBytes tag _ => tag.val

def encode : DownloadRecord → List UInt8
  | .broadcastJournalVctMessage message => BroadcastJournalVctMessage.encode message
  | .marketStatusBody message => MarketStatusBody.encode message
  | .marketStatusBody6521 message => MarketStatusBody.encode message
  | .marketStatusBody6531 message => MarketStatusBody.encode message
  | .marketStatusBody6571 message => MarketStatusBody.encode message
  | .downloadReferencePrice message => DownloadReferencePrice.encode message
  | .downloadLogonRecord message => DownloadLogonRecord.encode message
  | .downloadLogonRecord2321 message => DownloadLogonRecord.encode message
  | .downloadRecordBytes _ message => DownloadRecordBytes.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : DownloadRecord) : (encode message).length ≤ 2490332 := by
  cases message with
  | broadcastJournalVctMessage inner =>
    simp only [encode, BroadcastJournalVctMessage.encode_length]
    omega
  | marketStatusBody inner =>
    simp only [encode, MarketStatusBody.encode_length]
    omega
  | marketStatusBody6521 inner =>
    simp only [encode, MarketStatusBody.encode_length]
    omega
  | marketStatusBody6531 inner =>
    simp only [encode, MarketStatusBody.encode_length]
    omega
  | marketStatusBody6571 inner =>
    simp only [encode, MarketStatusBody.encode_length]
    omega
  | downloadReferencePrice inner =>
    have bound_inner := DownloadReferencePrice.encode_length_le inner
    simp only [encode]
    omega
  | downloadLogonRecord inner =>
    have bound_inner := DownloadLogonRecord.encode_length_le inner
    simp only [encode]
    omega
  | downloadLogonRecord2321 inner =>
    have bound_inner := DownloadLogonRecord.encode_length_le inner
    simp only [encode]
    omega
  | downloadRecordBytes _ inner =>
    have bound_inner := DownloadRecordBytes.encode_length_le inner
    simp only [encode]
    omega

/-- Decoded from the whole of the frame: a message that reads to its end takes it all, any other must leave nothing -/
def decode (tag : BitVec 16) (bytes : List UInt8) : Option DownloadRecord :=
  if h0 : tag = 6501 then (BroadcastJournalVctMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.broadcastJournalVctMessage message) else none
  else if h1 : tag = 6511 then (MarketStatusBody.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.marketStatusBody message) else none
  else if h2 : tag = 6521 then (MarketStatusBody.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.marketStatusBody6521 message) else none
  else if h3 : tag = 6531 then (MarketStatusBody.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.marketStatusBody6531 message) else none
  else if h4 : tag = 6571 then (MarketStatusBody.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.marketStatusBody6571 message) else none
  else if h5 : tag = 7338 then (DownloadReferencePrice.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.downloadReferencePrice message) else none
  else if h6 : tag = 2301 then (DownloadLogonRecord.decode bytes).map fun message => .downloadLogonRecord message
  else if h7 : tag = 2321 then (DownloadLogonRecord.decode bytes).map fun message => .downloadLogonRecord2321 message
  else (DownloadRecordBytes.decode bytes).map fun message => .downloadRecordBytes ⟨tag, h0, h1, h2, h3, h4, h5, h6, h7⟩ message

theorem decode_encode (message : DownloadRecord) :
    decode (tag message) (encode message) = some message := by
  cases message with
  | broadcastJournalVctMessage message => simp [decode, encode, tag, BroadcastJournalVctMessage.decode_encode_nil]
  | marketStatusBody message => simp [decode, encode, tag, MarketStatusBody.decode_encode_nil]
  | marketStatusBody6521 message => simp [decode, encode, tag, MarketStatusBody.decode_encode_nil]
  | marketStatusBody6531 message => simp [decode, encode, tag, MarketStatusBody.decode_encode_nil]
  | marketStatusBody6571 message => simp [decode, encode, tag, MarketStatusBody.decode_encode_nil]
  | downloadReferencePrice message => simp [decode, encode, tag, DownloadReferencePrice.decode_encode_nil]
  | downloadLogonRecord message => simp [decode, encode, tag, DownloadLogonRecord.decode_encode]
  | downloadLogonRecord2321 message => simp [decode, encode, tag, DownloadLogonRecord.decode_encode]
  | downloadRecordBytes t message =>
    obtain ⟨v, h0, h1, h2, h3, h4, h5, h6, h7⟩ := t
    simp only [tag, encode, decode, h0, h1, h2, h3, h4, h5, h6, h7, reduceDIte, DownloadRecordBytes.decode_encode, Option.map_some]

end DownloadRecord

/-- Message Record Message -/
structure MessageRecordMessage where
  innerLogTime : BitVec 32
  innerAlphaChar : Alpha 2
  innerTraderId : BitVec 32
  innerErrorCode : BitVec 16
  innerTimestamp : BitVec 64
  innerTimeStamp1 : BitVec 64
  innerTimeStamp2 : BitVec 64
  innerMessageLength : BitVec 16
  downloadRecord : DownloadRecord
  deriving DecidableEq, Repr

namespace MessageRecordMessage

def encode (message : MessageRecordMessage) : List UInt8 :=
  encodeUInt 2 (DownloadRecord.tag message.downloadRecord)
    ++ (encodeUInt 4 message.innerLogTime
    ++ (Alpha.encode message.innerAlphaChar
    ++ (encodeUIntLE 4 message.innerTraderId
    ++ (encodeUInt 2 message.innerErrorCode
    ++ (encodeUInt 8 message.innerTimestamp
    ++ (encodeUInt 8 message.innerTimeStamp1
    ++ (encodeUInt 8 message.innerTimeStamp2
    ++ (encodeUInt 2 message.innerMessageLength
    ++ (DownloadRecord.encode message.downloadRecord)))))))))

def decode (bytes : List UInt8) : Option MessageRecordMessage := do
  let (innerTransactionCode, bytes) ← decodeUInt 2 bytes
  let (innerLogTime, bytes) ← decodeUInt 4 bytes
  let (innerAlphaChar, bytes) ← Alpha.decode 2 bytes
  let (innerTraderId, bytes) ← decodeUIntLE 4 bytes
  let (innerErrorCode, bytes) ← decodeUInt 2 bytes
  let (innerTimestamp, bytes) ← decodeUInt 8 bytes
  let (innerTimeStamp1, bytes) ← decodeUInt 8 bytes
  let (innerTimeStamp2, bytes) ← decodeUInt 8 bytes
  let (innerMessageLength, bytes) ← decodeUInt 2 bytes
  let downloadRecord ← DownloadRecord.decode innerTransactionCode bytes
  pure { innerLogTime, innerAlphaChar, innerTraderId, innerErrorCode, innerTimestamp, innerTimeStamp1, innerTimeStamp2, innerMessageLength, downloadRecord }

theorem encode_length_pos (message : MessageRecordMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MessageRecordMessage) : (encode message).length ≤ 2490372 := by
  unfold encode
  cases message.downloadRecord with
  | broadcastJournalVctMessage inner =>
    simp only [DownloadRecord.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, BroadcastJournalVctMessage.encode_length]
    omega
  | marketStatusBody inner =>
    simp only [DownloadRecord.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, MarketStatusBody.encode_length]
    omega
  | marketStatusBody6521 inner =>
    simp only [DownloadRecord.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, MarketStatusBody.encode_length]
    omega
  | marketStatusBody6531 inner =>
    simp only [DownloadRecord.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, MarketStatusBody.encode_length]
    omega
  | marketStatusBody6571 inner =>
    simp only [DownloadRecord.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, MarketStatusBody.encode_length]
    omega
  | downloadReferencePrice inner =>
    have bound_inner := DownloadReferencePrice.encode_length_le inner
    simp only [DownloadRecord.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length]
    omega
  | downloadLogonRecord inner =>
    have bound_inner := DownloadLogonRecord.encode_length_le inner
    simp only [DownloadRecord.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length]
    omega
  | downloadLogonRecord2321 inner =>
    have bound_inner := DownloadLogonRecord.encode_length_le inner
    simp only [DownloadRecord.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length]
    omega
  | downloadRecordBytes _ inner =>
    have bound_inner := DownloadRecordBytes.encode_length_le inner
    simp only [DownloadRecord.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length]
    omega

theorem decode_encode (message : MessageRecordMessage) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [DownloadRecord.decode_encode, some_bind]
  rfl

end MessageRecordMessage

/-- Trailer Record Message: 0 bytes -/
structure TrailerRecordMessage where
  deriving DecidableEq, Repr

namespace TrailerRecordMessage

def encode (_ : TrailerRecordMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (TrailerRecordMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : TrailerRecordMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : TrailerRecordMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : TrailerRecordMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end TrailerRecordMessage

/-- Contract Desc: 28 bytes -/
structure ContractDesc where
  instrumentName : Alpha 6
  symbol : Alpha 10
  expiryDate : BitVec 32
  strikePrice : BitVec 32
  optionType : Alpha 2
  caLevel : BitVec 16
  deriving DecidableEq, Repr

namespace ContractDesc

def encode (message : ContractDesc) : List UInt8 :=
  Alpha.encode message.instrumentName
    ++ (Alpha.encode message.symbol
    ++ (encodeUInt 4 message.expiryDate
    ++ (encodeUInt 4 message.strikePrice
    ++ (Alpha.encode message.optionType
    ++ (encodeUInt 2 message.caLevel)))))

def decode (bytes : List UInt8) : Option (ContractDesc × List UInt8) := do
  let (instrumentName, bytes) ← Alpha.decode 6 bytes
  let (symbol, bytes) ← Alpha.decode 10 bytes
  let (expiryDate, bytes) ← decodeUInt 4 bytes
  let (strikePrice, bytes) ← decodeUInt 4 bytes
  let (optionType, bytes) ← Alpha.decode 2 bytes
  let (caLevel, bytes) ← decodeUInt 2 bytes
  pure ({ instrumentName, symbol, expiryDate, strikePrice, optionType, caLevel }, bytes)

@[simp] theorem encode_length (message : ContractDesc) : (encode message).length = 28 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : ContractDesc) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ContractDesc) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end ContractDesc

/-- Order Entry Body: 276 bytes -/
structure OrderEntryBody where
  participantType : ParticipantType
  reserved1 : Alpha 1
  competitorPeriod : BitVec 16
  solicitorPeriod : BitVec 16
  modifiedCancelledBy : ModifiedCancelledBy
  secondReserved1 : Alpha 1
  reasonCode : BitVec 16
  reserved4 : Alpha 4
  tokenNo : BitVec 32
  contractDesc : ContractDesc
  counterPartyBrokerId : Alpha 5
  thirdReserved1 : Alpha 1
  reserved2 : Alpha 2
  closeoutFlag : Alpha 1
  fourthReserved1 : Alpha 1
  orderType : BitVec 16
  orderNumber : Alpha 8
  accountNumber : Alpha 10
  bookType : BitVec 16
  buySellIndicator : BitVec 16
  disclosedVolume : BitVec 32
  disclosedVolumeRemaining : BitVec 32
  totalVolumeRemaining : BitVec 32
  volume : BitVec 32
  volumeFilledToday : BitVec 32
  price : BitVec 32
  triggerPrice : BitVec 32
  goodTillDate : BitVec 32
  entryDateTime : BitVec 32
  minimumFillAonVolume : BitVec 32
  lastModified : BitVec 32
  stOrderFlags : BitVec 16
  branchId : BitVec 16
  traderId : BitVec 32
  brokerId : Alpha 5
  cOrdFiller : Alpha 24
  openClose : Alpha 1
  settlor : Alpha 12
  proClientIndicator : BitVec 16
  settlementPeriod : BitVec 16
  additionalOrderFlags : BitVec 8
  fifthReserved1 : Alpha 1
  filler116 : Alpha 2
  filler17 : Alpha 1
  filler18 : Alpha 1
  nnfField : Alpha 8
  mktReplay : BitVec 64
  pan : Alpha 10
  algoId : BitVec 32
  secondReserved2 : Alpha 2
  lastActivityReference : BitVec 64
  reserved52 : Alpha 52
  deriving DecidableEq, Repr

namespace OrderEntryBody

def encode (message : OrderEntryBody) : List UInt8 :=
  ParticipantType.encode message.participantType
    ++ (Alpha.encode message.reserved1
    ++ (encodeUInt 2 message.competitorPeriod
    ++ (encodeUInt 2 message.solicitorPeriod
    ++ (ModifiedCancelledBy.encode message.modifiedCancelledBy
    ++ (Alpha.encode message.secondReserved1
    ++ (encodeUInt 2 message.reasonCode
    ++ (Alpha.encode message.reserved4
    ++ (encodeUInt 4 message.tokenNo
    ++ (ContractDesc.encode message.contractDesc
    ++ (Alpha.encode message.counterPartyBrokerId
    ++ (Alpha.encode message.thirdReserved1
    ++ (Alpha.encode message.reserved2
    ++ (Alpha.encode message.closeoutFlag
    ++ (Alpha.encode message.fourthReserved1
    ++ (encodeUInt 2 message.orderType
    ++ (Alpha.encode message.orderNumber
    ++ (Alpha.encode message.accountNumber
    ++ (encodeUInt 2 message.bookType
    ++ (encodeUInt 2 message.buySellIndicator
    ++ (encodeUInt 4 message.disclosedVolume
    ++ (encodeUInt 4 message.disclosedVolumeRemaining
    ++ (encodeUInt 4 message.totalVolumeRemaining
    ++ (encodeUInt 4 message.volume
    ++ (encodeUInt 4 message.volumeFilledToday
    ++ (encodeUInt 4 message.price
    ++ (encodeUInt 4 message.triggerPrice
    ++ (encodeUInt 4 message.goodTillDate
    ++ (encodeUInt 4 message.entryDateTime
    ++ (encodeUInt 4 message.minimumFillAonVolume
    ++ (encodeUInt 4 message.lastModified
    ++ (encodeUInt 2 message.stOrderFlags
    ++ (encodeUInt 2 message.branchId
    ++ (encodeUInt 4 message.traderId
    ++ (Alpha.encode message.brokerId
    ++ (Alpha.encode message.cOrdFiller
    ++ (Alpha.encode message.openClose
    ++ (Alpha.encode message.settlor
    ++ (encodeUInt 2 message.proClientIndicator
    ++ (encodeUInt 2 message.settlementPeriod
    ++ (encodeUIntLE 1 message.additionalOrderFlags
    ++ (Alpha.encode message.fifthReserved1
    ++ (Alpha.encode message.filler116
    ++ (Alpha.encode message.filler17
    ++ (Alpha.encode message.filler18
    ++ (Alpha.encode message.nnfField
    ++ (encodeUInt 8 message.mktReplay
    ++ (Alpha.encode message.pan
    ++ (encodeUInt 4 message.algoId
    ++ (Alpha.encode message.secondReserved2
    ++ (encodeUInt 8 message.lastActivityReference
    ++ (Alpha.encode message.reserved52)))))))))))))))))))))))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (OrderEntryBody × List UInt8) := do
  let (participantType, bytes) ← ParticipantType.decode bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (competitorPeriod, bytes) ← decodeUInt 2 bytes
  let (solicitorPeriod, bytes) ← decodeUInt 2 bytes
  let (modifiedCancelledBy, bytes) ← ModifiedCancelledBy.decode bytes
  let (secondReserved1, bytes) ← Alpha.decode 1 bytes
  let (reasonCode, bytes) ← decodeUInt 2 bytes
  let (reserved4, bytes) ← Alpha.decode 4 bytes
  let (tokenNo, bytes) ← decodeUInt 4 bytes
  let (contractDesc, bytes) ← ContractDesc.decode bytes
  let (counterPartyBrokerId, bytes) ← Alpha.decode 5 bytes
  let (thirdReserved1, bytes) ← Alpha.decode 1 bytes
  let (reserved2, bytes) ← Alpha.decode 2 bytes
  let (closeoutFlag, bytes) ← Alpha.decode 1 bytes
  let (fourthReserved1, bytes) ← Alpha.decode 1 bytes
  let (orderType, bytes) ← decodeUInt 2 bytes
  let (orderNumber, bytes) ← Alpha.decode 8 bytes
  let (accountNumber, bytes) ← Alpha.decode 10 bytes
  let (bookType, bytes) ← decodeUInt 2 bytes
  let (buySellIndicator, bytes) ← decodeUInt 2 bytes
  let (disclosedVolume, bytes) ← decodeUInt 4 bytes
  let (disclosedVolumeRemaining, bytes) ← decodeUInt 4 bytes
  let (totalVolumeRemaining, bytes) ← decodeUInt 4 bytes
  let (volume, bytes) ← decodeUInt 4 bytes
  let (volumeFilledToday, bytes) ← decodeUInt 4 bytes
  let (price, bytes) ← decodeUInt 4 bytes
  let (triggerPrice, bytes) ← decodeUInt 4 bytes
  let (goodTillDate, bytes) ← decodeUInt 4 bytes
  let (entryDateTime, bytes) ← decodeUInt 4 bytes
  let (minimumFillAonVolume, bytes) ← decodeUInt 4 bytes
  let (lastModified, bytes) ← decodeUInt 4 bytes
  let (stOrderFlags, bytes) ← decodeUInt 2 bytes
  let (branchId, bytes) ← decodeUInt 2 bytes
  let (traderId, bytes) ← decodeUInt 4 bytes
  let (brokerId, bytes) ← Alpha.decode 5 bytes
  let (cOrdFiller, bytes) ← Alpha.decode 24 bytes
  let (openClose, bytes) ← Alpha.decode 1 bytes
  let (settlor, bytes) ← Alpha.decode 12 bytes
  let (proClientIndicator, bytes) ← decodeUInt 2 bytes
  let (settlementPeriod, bytes) ← decodeUInt 2 bytes
  let (additionalOrderFlags, bytes) ← decodeUIntLE 1 bytes
  let (fifthReserved1, bytes) ← Alpha.decode 1 bytes
  let (filler116, bytes) ← Alpha.decode 2 bytes
  let (filler17, bytes) ← Alpha.decode 1 bytes
  let (filler18, bytes) ← Alpha.decode 1 bytes
  let (nnfField, bytes) ← Alpha.decode 8 bytes
  let (mktReplay, bytes) ← decodeUInt 8 bytes
  let (pan, bytes) ← Alpha.decode 10 bytes
  let (algoId, bytes) ← decodeUInt 4 bytes
  let (secondReserved2, bytes) ← Alpha.decode 2 bytes
  let (lastActivityReference, bytes) ← decodeUInt 8 bytes
  let (reserved52, bytes) ← Alpha.decode 52 bytes
  pure ({ participantType, reserved1, competitorPeriod, solicitorPeriod, modifiedCancelledBy, secondReserved1, reasonCode, reserved4, tokenNo, contractDesc, counterPartyBrokerId, thirdReserved1, reserved2, closeoutFlag, fourthReserved1, orderType, orderNumber, accountNumber, bookType, buySellIndicator, disclosedVolume, disclosedVolumeRemaining, totalVolumeRemaining, volume, volumeFilledToday, price, triggerPrice, goodTillDate, entryDateTime, minimumFillAonVolume, lastModified, stOrderFlags, branchId, traderId, brokerId, cOrdFiller, openClose, settlor, proClientIndicator, settlementPeriod, additionalOrderFlags, fifthReserved1, filler116, filler17, filler18, nnfField, mktReplay, pan, algoId, secondReserved2, lastActivityReference, reserved52 }, bytes)

@[simp] theorem encode_length (message : OrderEntryBody) : (encode message).length = 276 := by
  unfold encode
  simp only [List.length_append, ParticipantType.encode_length, Alpha.encode_length, encodeUInt_length, ModifiedCancelledBy.encode_length, ContractDesc.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : OrderEntryBody) : (encode message).length > 0 := by
  rw [encode_length]
  decide

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : OrderEntryBody) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, ParticipantType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, ModifiedCancelledBy.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, ContractDesc.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end OrderEntryBody

/-- Order Confirmation Message: 276 bytes -/
structure OrderConfirmationMessage where
  orderEntryBody : OrderEntryBody
  deriving DecidableEq, Repr

namespace OrderConfirmationMessage

def encode (message : OrderConfirmationMessage) : List UInt8 :=
  OrderEntryBody.encode message.orderEntryBody

def decode (bytes : List UInt8) : Option (OrderConfirmationMessage × List UInt8) := do
  let (orderEntryBody, bytes) ← OrderEntryBody.decode bytes
  pure ({ orderEntryBody }, bytes)

@[simp] theorem encode_length (message : OrderConfirmationMessage) : (encode message).length = 276 := by
  unfold encode
  simp only [OrderEntryBody.encode_length]

theorem encode_length_pos (message : OrderConfirmationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OrderConfirmationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [OrderEntryBody.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : OrderConfirmationMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end OrderConfirmationMessage

/-- Order Modification Confirmation Message: 276 bytes -/
structure OrderModificationConfirmationMessage where
  orderEntryBody : OrderEntryBody
  deriving DecidableEq, Repr

namespace OrderModificationConfirmationMessage

def encode (message : OrderModificationConfirmationMessage) : List UInt8 :=
  OrderEntryBody.encode message.orderEntryBody

def decode (bytes : List UInt8) : Option (OrderModificationConfirmationMessage × List UInt8) := do
  let (orderEntryBody, bytes) ← OrderEntryBody.decode bytes
  pure ({ orderEntryBody }, bytes)

@[simp] theorem encode_length (message : OrderModificationConfirmationMessage) : (encode message).length = 276 := by
  unfold encode
  simp only [OrderEntryBody.encode_length]

theorem encode_length_pos (message : OrderModificationConfirmationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OrderModificationConfirmationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [OrderEntryBody.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : OrderModificationConfirmationMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end OrderModificationConfirmationMessage

/-- Order Response Message: 276 bytes -/
structure OrderResponseMessage where
  orderEntryBody : OrderEntryBody
  deriving DecidableEq, Repr

namespace OrderResponseMessage

def encode (message : OrderResponseMessage) : List UInt8 :=
  OrderEntryBody.encode message.orderEntryBody

def decode (bytes : List UInt8) : Option (OrderResponseMessage × List UInt8) := do
  let (orderEntryBody, bytes) ← OrderEntryBody.decode bytes
  pure ({ orderEntryBody }, bytes)

@[simp] theorem encode_length (message : OrderResponseMessage) : (encode message).length = 276 := by
  unfold encode
  simp only [OrderEntryBody.encode_length]

theorem encode_length_pos (message : OrderResponseMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OrderResponseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [OrderEntryBody.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : OrderResponseMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end OrderResponseMessage

/-- Ms Spd Leg Info: 80 bytes -/
structure MsSpdLegInfo where
  token2 : BitVec 32
  contractDesc : ContractDesc
  opBrokerId2 : Alpha 5
  fillerx2 : Alpha 1
  orderType2 : BitVec 16
  buySell2 : BitVec 16
  disclosedVol2 : BitVec 32
  disclosedVolRemaining2 : BitVec 32
  totalVolRemaining2 : BitVec 32
  volume2 : BitVec 32
  volumeFilledToday2 : BitVec 32
  price2 : BitVec 32
  triggerPrice2 : BitVec 32
  minFillAon2 : BitVec 32
  stOrderFlags : BitVec 16
  openClose2 : Alpha 1
  additionalOrderFlags : BitVec 8
  reserved1 : Alpha 1
  fillerY : Alpha 1
  deriving DecidableEq, Repr

namespace MsSpdLegInfo

def encode (message : MsSpdLegInfo) : List UInt8 :=
  encodeUInt 4 message.token2
    ++ (ContractDesc.encode message.contractDesc
    ++ (Alpha.encode message.opBrokerId2
    ++ (Alpha.encode message.fillerx2
    ++ (encodeUInt 2 message.orderType2
    ++ (encodeUInt 2 message.buySell2
    ++ (encodeUInt 4 message.disclosedVol2
    ++ (encodeUInt 4 message.disclosedVolRemaining2
    ++ (encodeUInt 4 message.totalVolRemaining2
    ++ (encodeUInt 4 message.volume2
    ++ (encodeUInt 4 message.volumeFilledToday2
    ++ (encodeUInt 4 message.price2
    ++ (encodeUInt 4 message.triggerPrice2
    ++ (encodeUInt 4 message.minFillAon2
    ++ (encodeUInt 2 message.stOrderFlags
    ++ (Alpha.encode message.openClose2
    ++ (encodeUIntLE 1 message.additionalOrderFlags
    ++ (Alpha.encode message.reserved1
    ++ (Alpha.encode message.fillerY))))))))))))))))))

def decode (bytes : List UInt8) : Option (MsSpdLegInfo × List UInt8) := do
  let (token2, bytes) ← decodeUInt 4 bytes
  let (contractDesc, bytes) ← ContractDesc.decode bytes
  let (opBrokerId2, bytes) ← Alpha.decode 5 bytes
  let (fillerx2, bytes) ← Alpha.decode 1 bytes
  let (orderType2, bytes) ← decodeUInt 2 bytes
  let (buySell2, bytes) ← decodeUInt 2 bytes
  let (disclosedVol2, bytes) ← decodeUInt 4 bytes
  let (disclosedVolRemaining2, bytes) ← decodeUInt 4 bytes
  let (totalVolRemaining2, bytes) ← decodeUInt 4 bytes
  let (volume2, bytes) ← decodeUInt 4 bytes
  let (volumeFilledToday2, bytes) ← decodeUInt 4 bytes
  let (price2, bytes) ← decodeUInt 4 bytes
  let (triggerPrice2, bytes) ← decodeUInt 4 bytes
  let (minFillAon2, bytes) ← decodeUInt 4 bytes
  let (stOrderFlags, bytes) ← decodeUInt 2 bytes
  let (openClose2, bytes) ← Alpha.decode 1 bytes
  let (additionalOrderFlags, bytes) ← decodeUIntLE 1 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (fillerY, bytes) ← Alpha.decode 1 bytes
  pure ({ token2, contractDesc, opBrokerId2, fillerx2, orderType2, buySell2, disclosedVol2, disclosedVolRemaining2, totalVolRemaining2, volume2, volumeFilledToday2, price2, triggerPrice2, minFillAon2, stOrderFlags, openClose2, additionalOrderFlags, reserved1, fillerY }, bytes)

@[simp] theorem encode_length (message : MsSpdLegInfo) : (encode message).length = 80 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, ContractDesc.encode_length, Alpha.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : MsSpdLegInfo) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MsSpdLegInfo) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, ContractDesc.decode_encode, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end MsSpdLegInfo

/-- Spread Order Body: 440 bytes -/
structure SpreadOrderBody where
  participantType1 : Alpha 1
  filler1 : Alpha 1
  competitorPeriod1 : BitVec 16
  solicitorPeriod1 : BitVec 16
  modCxlBy1 : Alpha 1
  filler9 : Alpha 1
  reasonCode1 : BitVec 16
  startAlpha1 : Alpha 2
  endAlpha1 : Alpha 2
  token1 : BitVec 32
  contractDesc : ContractDesc
  opBrokerId1 : Alpha 5
  fillerx1 : Alpha 1
  fillerOptions1 : Alpha 3
  fillery1 : Alpha 1
  orderType1 : BitVec 16
  orderNumber1 : Alpha 8
  accountNumber1 : Alpha 10
  bookType1 : BitVec 16
  buySell1 : BitVec 16
  disclosedVol1 : BitVec 32
  disclosedVolRemaining1 : BitVec 32
  totalVolRemaining1 : BitVec 32
  volume1 : BitVec 32
  volumeFilledToday1 : BitVec 32
  price1 : BitVec 32
  triggerPrice1 : BitVec 32
  goodTillDate1 : BitVec 32
  entryDateTime1 : BitVec 32
  minFillAon1 : BitVec 32
  lastModified1 : BitVec 32
  stOrderFlags : BitVec 16
  branchId1 : BitVec 16
  traderId1 : BitVec 32
  brokerId1 : Alpha 5
  cOrdFiller : Alpha 24
  openClose1 : Alpha 1
  settlor1 : Alpha 12
  proClient1 : BitVec 16
  settlementPeriod1 : BitVec 16
  additionalOrderFlags : BitVec 8
  reserved1 : Alpha 1
  filler116 : Alpha 2
  filler17 : Alpha 1
  filler18 : Alpha 1
  nnfField : Alpha 8
  mktReplay : BitVec 64
  pan : Alpha 10
  algoId : BitVec 32
  reserved2 : Alpha 2
  lastActivityReference : BitVec 64
  reserved52 : Alpha 52
  priceDiff : BitVec 32
  msSpdLegInfo : Exact 2 MsSpdLegInfo
  deriving DecidableEq, Repr

namespace SpreadOrderBody

def encode (message : SpreadOrderBody) : List UInt8 :=
  Alpha.encode message.participantType1
    ++ (Alpha.encode message.filler1
    ++ (encodeUInt 2 message.competitorPeriod1
    ++ (encodeUInt 2 message.solicitorPeriod1
    ++ (Alpha.encode message.modCxlBy1
    ++ (Alpha.encode message.filler9
    ++ (encodeUInt 2 message.reasonCode1
    ++ (Alpha.encode message.startAlpha1
    ++ (Alpha.encode message.endAlpha1
    ++ (encodeUInt 4 message.token1
    ++ (ContractDesc.encode message.contractDesc
    ++ (Alpha.encode message.opBrokerId1
    ++ (Alpha.encode message.fillerx1
    ++ (Alpha.encode message.fillerOptions1
    ++ (Alpha.encode message.fillery1
    ++ (encodeUInt 2 message.orderType1
    ++ (Alpha.encode message.orderNumber1
    ++ (Alpha.encode message.accountNumber1
    ++ (encodeUInt 2 message.bookType1
    ++ (encodeUInt 2 message.buySell1
    ++ (encodeUInt 4 message.disclosedVol1
    ++ (encodeUInt 4 message.disclosedVolRemaining1
    ++ (encodeUInt 4 message.totalVolRemaining1
    ++ (encodeUInt 4 message.volume1
    ++ (encodeUInt 4 message.volumeFilledToday1
    ++ (encodeUInt 4 message.price1
    ++ (encodeUInt 4 message.triggerPrice1
    ++ (encodeUInt 4 message.goodTillDate1
    ++ (encodeUInt 4 message.entryDateTime1
    ++ (encodeUInt 4 message.minFillAon1
    ++ (encodeUInt 4 message.lastModified1
    ++ (encodeUInt 2 message.stOrderFlags
    ++ (encodeUInt 2 message.branchId1
    ++ (encodeUInt 4 message.traderId1
    ++ (Alpha.encode message.brokerId1
    ++ (Alpha.encode message.cOrdFiller
    ++ (Alpha.encode message.openClose1
    ++ (Alpha.encode message.settlor1
    ++ (encodeUInt 2 message.proClient1
    ++ (encodeUInt 2 message.settlementPeriod1
    ++ (encodeUIntLE 1 message.additionalOrderFlags
    ++ (Alpha.encode message.reserved1
    ++ (Alpha.encode message.filler116
    ++ (Alpha.encode message.filler17
    ++ (Alpha.encode message.filler18
    ++ (Alpha.encode message.nnfField
    ++ (encodeUInt 8 message.mktReplay
    ++ (Alpha.encode message.pan
    ++ (encodeUInt 4 message.algoId
    ++ (Alpha.encode message.reserved2
    ++ (encodeUInt 8 message.lastActivityReference
    ++ (Alpha.encode message.reserved52
    ++ (encodeUInt 4 message.priceDiff
    ++ (encodeMany MsSpdLegInfo.encode message.msSpdLegInfo.val)))))))))))))))))))))))))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (SpreadOrderBody × List UInt8) := do
  let (participantType1, bytes) ← Alpha.decode 1 bytes
  let (filler1, bytes) ← Alpha.decode 1 bytes
  let (competitorPeriod1, bytes) ← decodeUInt 2 bytes
  let (solicitorPeriod1, bytes) ← decodeUInt 2 bytes
  let (modCxlBy1, bytes) ← Alpha.decode 1 bytes
  let (filler9, bytes) ← Alpha.decode 1 bytes
  let (reasonCode1, bytes) ← decodeUInt 2 bytes
  let (startAlpha1, bytes) ← Alpha.decode 2 bytes
  let (endAlpha1, bytes) ← Alpha.decode 2 bytes
  let (token1, bytes) ← decodeUInt 4 bytes
  let (contractDesc, bytes) ← ContractDesc.decode bytes
  let (opBrokerId1, bytes) ← Alpha.decode 5 bytes
  let (fillerx1, bytes) ← Alpha.decode 1 bytes
  let (fillerOptions1, bytes) ← Alpha.decode 3 bytes
  let (fillery1, bytes) ← Alpha.decode 1 bytes
  let (orderType1, bytes) ← decodeUInt 2 bytes
  let (orderNumber1, bytes) ← Alpha.decode 8 bytes
  let (accountNumber1, bytes) ← Alpha.decode 10 bytes
  let (bookType1, bytes) ← decodeUInt 2 bytes
  let (buySell1, bytes) ← decodeUInt 2 bytes
  let (disclosedVol1, bytes) ← decodeUInt 4 bytes
  let (disclosedVolRemaining1, bytes) ← decodeUInt 4 bytes
  let (totalVolRemaining1, bytes) ← decodeUInt 4 bytes
  let (volume1, bytes) ← decodeUInt 4 bytes
  let (volumeFilledToday1, bytes) ← decodeUInt 4 bytes
  let (price1, bytes) ← decodeUInt 4 bytes
  let (triggerPrice1, bytes) ← decodeUInt 4 bytes
  let (goodTillDate1, bytes) ← decodeUInt 4 bytes
  let (entryDateTime1, bytes) ← decodeUInt 4 bytes
  let (minFillAon1, bytes) ← decodeUInt 4 bytes
  let (lastModified1, bytes) ← decodeUInt 4 bytes
  let (stOrderFlags, bytes) ← decodeUInt 2 bytes
  let (branchId1, bytes) ← decodeUInt 2 bytes
  let (traderId1, bytes) ← decodeUInt 4 bytes
  let (brokerId1, bytes) ← Alpha.decode 5 bytes
  let (cOrdFiller, bytes) ← Alpha.decode 24 bytes
  let (openClose1, bytes) ← Alpha.decode 1 bytes
  let (settlor1, bytes) ← Alpha.decode 12 bytes
  let (proClient1, bytes) ← decodeUInt 2 bytes
  let (settlementPeriod1, bytes) ← decodeUInt 2 bytes
  let (additionalOrderFlags, bytes) ← decodeUIntLE 1 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (filler116, bytes) ← Alpha.decode 2 bytes
  let (filler17, bytes) ← Alpha.decode 1 bytes
  let (filler18, bytes) ← Alpha.decode 1 bytes
  let (nnfField, bytes) ← Alpha.decode 8 bytes
  let (mktReplay, bytes) ← decodeUInt 8 bytes
  let (pan, bytes) ← Alpha.decode 10 bytes
  let (algoId, bytes) ← decodeUInt 4 bytes
  let (reserved2, bytes) ← Alpha.decode 2 bytes
  let (lastActivityReference, bytes) ← decodeUInt 8 bytes
  let (reserved52, bytes) ← Alpha.decode 52 bytes
  let (priceDiff, bytes) ← decodeUInt 4 bytes
  let (msSpdLegInfo_, bytes) ← decodeMany MsSpdLegInfo.decode 2 bytes
  if fits_msSpdLegInfo : msSpdLegInfo_.length = 2 then
    pure ({ participantType1, filler1, competitorPeriod1, solicitorPeriod1, modCxlBy1, filler9, reasonCode1, startAlpha1, endAlpha1, token1, contractDesc, opBrokerId1, fillerx1, fillerOptions1, fillery1, orderType1, orderNumber1, accountNumber1, bookType1, buySell1, disclosedVol1, disclosedVolRemaining1, totalVolRemaining1, volume1, volumeFilledToday1, price1, triggerPrice1, goodTillDate1, entryDateTime1, minFillAon1, lastModified1, stOrderFlags, branchId1, traderId1, brokerId1, cOrdFiller, openClose1, settlor1, proClient1, settlementPeriod1, additionalOrderFlags, reserved1, filler116, filler17, filler18, nnfField, mktReplay, pan, algoId, reserved2, lastActivityReference, reserved52, priceDiff, msSpdLegInfo := ⟨msSpdLegInfo_, fits_msSpdLegInfo⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : SpreadOrderBody) : (encode message).length = 440 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length, ContractDesc.encode_length, encodeUIntLE_length, encodeMany_length_const MsSpdLegInfo.encode 80 MsSpdLegInfo.encode_length, message.msSpdLegInfo.length_eq]

theorem encode_length_pos (message : SpreadOrderBody) : (encode message).length > 0 := by
  rw [encode_length]
  decide

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : SpreadOrderBody) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, ContractDesc.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 2 MsSpdLegInfo.encode MsSpdLegInfo.decode MsSpdLegInfo.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.msSpdLegInfo.length_eq]
  rfl

end SpreadOrderBody

/-- Spread Order Response Message: 440 bytes -/
structure SpreadOrderResponseMessage where
  spreadOrderBody : SpreadOrderBody
  deriving DecidableEq, Repr

namespace SpreadOrderResponseMessage

def encode (message : SpreadOrderResponseMessage) : List UInt8 :=
  SpreadOrderBody.encode message.spreadOrderBody

def decode (bytes : List UInt8) : Option (SpreadOrderResponseMessage × List UInt8) := do
  let (spreadOrderBody, bytes) ← SpreadOrderBody.decode bytes
  pure ({ spreadOrderBody }, bytes)

@[simp] theorem encode_length (message : SpreadOrderResponseMessage) : (encode message).length = 440 := by
  unfold encode
  simp only [SpreadOrderBody.encode_length]

theorem encode_length_pos (message : SpreadOrderResponseMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SpreadOrderResponseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [SpreadOrderBody.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : SpreadOrderResponseMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end SpreadOrderResponseMessage

/-- Trade Confirmation Message: 256 bytes -/
structure TradeConfirmationMessage where
  responseOrderNumber : Alpha 8
  brokerId : Alpha 5
  reserved1 : Alpha 1
  traderNumber : BitVec 32
  accountNumber : Alpha 10
  buySellIndicator : BitVec 16
  originalVolume : BitVec 32
  disclosedVolume : BitVec 32
  remainingVolume : BitVec 32
  disclosedVolumeRemaining : BitVec 32
  price : BitVec 32
  stOrderFlags : BitVec 16
  goodTillDate : BitVec 32
  fillNumber : BitVec 32
  fillQuantity : BitVec 32
  fillPrice : BitVec 32
  volumeFilledToday : BitVec 32
  activityType : Alpha 2
  activityTime : BitVec 32
  counterTraderOrderNumber : Alpha 8
  counterBrokerId : Alpha 5
  secondReserved1 : Alpha 1
  token : BitVec 32
  contractDesc : ContractDesc
  openClose : Alpha 1
  oldOpenClose : Alpha 1
  tradeBookType : Alpha 1
  thirdReserved1 : Alpha 1
  reserved4 : Alpha 4
  oldAccountNumber : Alpha 10
  participant : Alpha 12
  oldParticipant : Alpha 12
  additionalOrderFlags : BitVec 8
  fourthReserved1 : Alpha 1
  fifthReserved1 : Alpha 1
  sixthReserved1 : Alpha 1
  pan : Alpha 10
  oldPan : Alpha 10
  algoId : BitVec 32
  reserved2 : Alpha 2
  lastActivityReference : BitVec 64
  reserved52 : Alpha 52
  deriving DecidableEq, Repr

namespace TradeConfirmationMessage

def encode (message : TradeConfirmationMessage) : List UInt8 :=
  Alpha.encode message.responseOrderNumber
    ++ (Alpha.encode message.brokerId
    ++ (Alpha.encode message.reserved1
    ++ (encodeUInt 4 message.traderNumber
    ++ (Alpha.encode message.accountNumber
    ++ (encodeUInt 2 message.buySellIndicator
    ++ (encodeUInt 4 message.originalVolume
    ++ (encodeUInt 4 message.disclosedVolume
    ++ (encodeUInt 4 message.remainingVolume
    ++ (encodeUInt 4 message.disclosedVolumeRemaining
    ++ (encodeUInt 4 message.price
    ++ (encodeUInt 2 message.stOrderFlags
    ++ (encodeUInt 4 message.goodTillDate
    ++ (encodeUInt 4 message.fillNumber
    ++ (encodeUInt 4 message.fillQuantity
    ++ (encodeUInt 4 message.fillPrice
    ++ (encodeUInt 4 message.volumeFilledToday
    ++ (Alpha.encode message.activityType
    ++ (encodeUInt 4 message.activityTime
    ++ (Alpha.encode message.counterTraderOrderNumber
    ++ (Alpha.encode message.counterBrokerId
    ++ (Alpha.encode message.secondReserved1
    ++ (encodeUInt 4 message.token
    ++ (ContractDesc.encode message.contractDesc
    ++ (Alpha.encode message.openClose
    ++ (Alpha.encode message.oldOpenClose
    ++ (Alpha.encode message.tradeBookType
    ++ (Alpha.encode message.thirdReserved1
    ++ (Alpha.encode message.reserved4
    ++ (Alpha.encode message.oldAccountNumber
    ++ (Alpha.encode message.participant
    ++ (Alpha.encode message.oldParticipant
    ++ (encodeUIntLE 1 message.additionalOrderFlags
    ++ (Alpha.encode message.fourthReserved1
    ++ (Alpha.encode message.fifthReserved1
    ++ (Alpha.encode message.sixthReserved1
    ++ (Alpha.encode message.pan
    ++ (Alpha.encode message.oldPan
    ++ (encodeUInt 4 message.algoId
    ++ (Alpha.encode message.reserved2
    ++ (encodeUInt 8 message.lastActivityReference
    ++ (Alpha.encode message.reserved52)))))))))))))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (TradeConfirmationMessage × List UInt8) := do
  let (responseOrderNumber, bytes) ← Alpha.decode 8 bytes
  let (brokerId, bytes) ← Alpha.decode 5 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (traderNumber, bytes) ← decodeUInt 4 bytes
  let (accountNumber, bytes) ← Alpha.decode 10 bytes
  let (buySellIndicator, bytes) ← decodeUInt 2 bytes
  let (originalVolume, bytes) ← decodeUInt 4 bytes
  let (disclosedVolume, bytes) ← decodeUInt 4 bytes
  let (remainingVolume, bytes) ← decodeUInt 4 bytes
  let (disclosedVolumeRemaining, bytes) ← decodeUInt 4 bytes
  let (price, bytes) ← decodeUInt 4 bytes
  let (stOrderFlags, bytes) ← decodeUInt 2 bytes
  let (goodTillDate, bytes) ← decodeUInt 4 bytes
  let (fillNumber, bytes) ← decodeUInt 4 bytes
  let (fillQuantity, bytes) ← decodeUInt 4 bytes
  let (fillPrice, bytes) ← decodeUInt 4 bytes
  let (volumeFilledToday, bytes) ← decodeUInt 4 bytes
  let (activityType, bytes) ← Alpha.decode 2 bytes
  let (activityTime, bytes) ← decodeUInt 4 bytes
  let (counterTraderOrderNumber, bytes) ← Alpha.decode 8 bytes
  let (counterBrokerId, bytes) ← Alpha.decode 5 bytes
  let (secondReserved1, bytes) ← Alpha.decode 1 bytes
  let (token, bytes) ← decodeUInt 4 bytes
  let (contractDesc, bytes) ← ContractDesc.decode bytes
  let (openClose, bytes) ← Alpha.decode 1 bytes
  let (oldOpenClose, bytes) ← Alpha.decode 1 bytes
  let (tradeBookType, bytes) ← Alpha.decode 1 bytes
  let (thirdReserved1, bytes) ← Alpha.decode 1 bytes
  let (reserved4, bytes) ← Alpha.decode 4 bytes
  let (oldAccountNumber, bytes) ← Alpha.decode 10 bytes
  let (participant, bytes) ← Alpha.decode 12 bytes
  let (oldParticipant, bytes) ← Alpha.decode 12 bytes
  let (additionalOrderFlags, bytes) ← decodeUIntLE 1 bytes
  let (fourthReserved1, bytes) ← Alpha.decode 1 bytes
  let (fifthReserved1, bytes) ← Alpha.decode 1 bytes
  let (sixthReserved1, bytes) ← Alpha.decode 1 bytes
  let (pan, bytes) ← Alpha.decode 10 bytes
  let (oldPan, bytes) ← Alpha.decode 10 bytes
  let (algoId, bytes) ← decodeUInt 4 bytes
  let (reserved2, bytes) ← Alpha.decode 2 bytes
  let (lastActivityReference, bytes) ← decodeUInt 8 bytes
  let (reserved52, bytes) ← Alpha.decode 52 bytes
  pure ({ responseOrderNumber, brokerId, reserved1, traderNumber, accountNumber, buySellIndicator, originalVolume, disclosedVolume, remainingVolume, disclosedVolumeRemaining, price, stOrderFlags, goodTillDate, fillNumber, fillQuantity, fillPrice, volumeFilledToday, activityType, activityTime, counterTraderOrderNumber, counterBrokerId, secondReserved1, token, contractDesc, openClose, oldOpenClose, tradeBookType, thirdReserved1, reserved4, oldAccountNumber, participant, oldParticipant, additionalOrderFlags, fourthReserved1, fifthReserved1, sixthReserved1, pan, oldPan, algoId, reserved2, lastActivityReference, reserved52 }, bytes)

@[simp] theorem encode_length (message : TradeConfirmationMessage) : (encode message).length = 256 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length, ContractDesc.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : TradeConfirmationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : TradeConfirmationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, ContractDesc.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : TradeConfirmationMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end TradeConfirmationMessage

/-- Instrument User: 64 bytes -/
structure InstrumentUser where
  branchBuyValueLimit : Alpha 8
  branchSellValueLimit : Alpha 8
  branchUsedBuyValueLimit : Alpha 8
  branchUsedSellValueLimit : Alpha 8
  userOrderBuyValueLimit : Alpha 8
  userOrderSellValueLimit : Alpha 8
  userOrderUsedBuyValueLimit : Alpha 8
  userOrderUsedSellValueLimit : Alpha 8
  deriving DecidableEq, Repr

namespace InstrumentUser

def encode (message : InstrumentUser) : List UInt8 :=
  Alpha.encode message.branchBuyValueLimit
    ++ (Alpha.encode message.branchSellValueLimit
    ++ (Alpha.encode message.branchUsedBuyValueLimit
    ++ (Alpha.encode message.branchUsedSellValueLimit
    ++ (Alpha.encode message.userOrderBuyValueLimit
    ++ (Alpha.encode message.userOrderSellValueLimit
    ++ (Alpha.encode message.userOrderUsedBuyValueLimit
    ++ (Alpha.encode message.userOrderUsedSellValueLimit)))))))

def decode (bytes : List UInt8) : Option (InstrumentUser × List UInt8) := do
  let (branchBuyValueLimit, bytes) ← Alpha.decode 8 bytes
  let (branchSellValueLimit, bytes) ← Alpha.decode 8 bytes
  let (branchUsedBuyValueLimit, bytes) ← Alpha.decode 8 bytes
  let (branchUsedSellValueLimit, bytes) ← Alpha.decode 8 bytes
  let (userOrderBuyValueLimit, bytes) ← Alpha.decode 8 bytes
  let (userOrderSellValueLimit, bytes) ← Alpha.decode 8 bytes
  let (userOrderUsedBuyValueLimit, bytes) ← Alpha.decode 8 bytes
  let (userOrderUsedSellValueLimit, bytes) ← Alpha.decode 8 bytes
  pure ({ branchBuyValueLimit, branchSellValueLimit, branchUsedBuyValueLimit, branchUsedSellValueLimit, userOrderBuyValueLimit, userOrderSellValueLimit, userOrderUsedBuyValueLimit, userOrderUsedSellValueLimit }, bytes)

@[simp] theorem encode_length (message : InstrumentUser) : (encode message).length = 64 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length]

theorem encode_length_pos (message : InstrumentUser) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : InstrumentUser) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end InstrumentUser

/-- User Order Limit Update Message: 166 bytes -/
structure UserOrderLimitUpdateMessage where
  brokerId : Alpha 5
  branchId : BitVec 16
  userName : Alpha 25
  userId : BitVec 32
  userType : BitVec 16
  instrumentUser : Exact 2 InstrumentUser
  deriving DecidableEq, Repr

namespace UserOrderLimitUpdateMessage

def encode (message : UserOrderLimitUpdateMessage) : List UInt8 :=
  Alpha.encode message.brokerId
    ++ (encodeUInt 2 message.branchId
    ++ (Alpha.encode message.userName
    ++ (encodeUInt 4 message.userId
    ++ (encodeUInt 2 message.userType
    ++ (encodeMany InstrumentUser.encode message.instrumentUser.val)))))

def decode (bytes : List UInt8) : Option (UserOrderLimitUpdateMessage × List UInt8) := do
  let (brokerId, bytes) ← Alpha.decode 5 bytes
  let (branchId, bytes) ← decodeUInt 2 bytes
  let (userName, bytes) ← Alpha.decode 25 bytes
  let (userId, bytes) ← decodeUInt 4 bytes
  let (userType, bytes) ← decodeUInt 2 bytes
  let (instrumentUser_, bytes) ← decodeMany InstrumentUser.decode 2 bytes
  if fits_instrumentUser : instrumentUser_.length = 2 then
    pure ({ brokerId, branchId, userName, userId, userType, instrumentUser := ⟨instrumentUser_, fits_instrumentUser⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : UserOrderLimitUpdateMessage) : (encode message).length = 166 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length, encodeMany_length_const InstrumentUser.encode 64 InstrumentUser.encode_length, message.instrumentUser.length_eq]

theorem encode_length_pos (message : UserOrderLimitUpdateMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : UserOrderLimitUpdateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 2 InstrumentUser.encode InstrumentUser.decode InstrumentUser.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.instrumentUser.length_eq]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : UserOrderLimitUpdateMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end UserOrderLimitUpdateMessage

/-- Dealer Limit Update Message: 25 bytes -/
structure DealerLimitUpdateMessage where
  brokerId : Alpha 5
  userId : BitVec 32
  ordQtyBuff : Alpha 8
  ordValBuff : Alpha 8
  deriving DecidableEq, Repr

namespace DealerLimitUpdateMessage

def encode (message : DealerLimitUpdateMessage) : List UInt8 :=
  Alpha.encode message.brokerId
    ++ (encodeUInt 4 message.userId
    ++ (Alpha.encode message.ordQtyBuff
    ++ (Alpha.encode message.ordValBuff)))

def decode (bytes : List UInt8) : Option (DealerLimitUpdateMessage × List UInt8) := do
  let (brokerId, bytes) ← Alpha.decode 5 bytes
  let (userId, bytes) ← decodeUInt 4 bytes
  let (ordQtyBuff, bytes) ← Alpha.decode 8 bytes
  let (ordValBuff, bytes) ← Alpha.decode 8 bytes
  pure ({ brokerId, userId, ordQtyBuff, ordValBuff }, bytes)

@[simp] theorem encode_length (message : DealerLimitUpdateMessage) : (encode message).length = 25 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : DealerLimitUpdateMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : DealerLimitUpdateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : DealerLimitUpdateMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end DealerLimitUpdateMessage

/-- Spread Order Limit Update Message: 25 bytes -/
structure SpreadOrderLimitUpdateMessage where
  brokerId : Alpha 5
  userId : BitVec 32
  spdOrdQtyBuff : Alpha 8
  spdOrdValBuff : Alpha 8
  deriving DecidableEq, Repr

namespace SpreadOrderLimitUpdateMessage

def encode (message : SpreadOrderLimitUpdateMessage) : List UInt8 :=
  Alpha.encode message.brokerId
    ++ (encodeUInt 4 message.userId
    ++ (Alpha.encode message.spdOrdQtyBuff
    ++ (Alpha.encode message.spdOrdValBuff)))

def decode (bytes : List UInt8) : Option (SpreadOrderLimitUpdateMessage × List UInt8) := do
  let (brokerId, bytes) ← Alpha.decode 5 bytes
  let (userId, bytes) ← decodeUInt 4 bytes
  let (spdOrdQtyBuff, bytes) ← Alpha.decode 8 bytes
  let (spdOrdValBuff, bytes) ← Alpha.decode 8 bytes
  pure ({ brokerId, userId, spdOrdQtyBuff, spdOrdValBuff }, bytes)

@[simp] theorem encode_length (message : SpreadOrderLimitUpdateMessage) : (encode message).length = 25 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : SpreadOrderLimitUpdateMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SpreadOrderLimitUpdateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : SpreadOrderLimitUpdateMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end SpreadOrderLimitUpdateMessage

/-- Control Message To Trader Message: 249 bytes -/
structure ControlMessageToTraderMessage where
  traderId : BitVec 32
  actionCode : Alpha 3
  reserved1 : Alpha 1
  broadCastMessageLength : BitVec 16
  broadCastMessage : Alpha 239
  deriving DecidableEq, Repr

namespace ControlMessageToTraderMessage

def encode (message : ControlMessageToTraderMessage) : List UInt8 :=
  encodeUInt 4 message.traderId
    ++ (Alpha.encode message.actionCode
    ++ (Alpha.encode message.reserved1
    ++ (encodeUInt 2 message.broadCastMessageLength
    ++ (Alpha.encode message.broadCastMessage))))

def decode (bytes : List UInt8) : Option (ControlMessageToTraderMessage × List UInt8) := do
  let (traderId, bytes) ← decodeUInt 4 bytes
  let (actionCode, bytes) ← Alpha.decode 3 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (broadCastMessageLength, bytes) ← decodeUInt 2 bytes
  let (broadCastMessage, bytes) ← Alpha.decode 239 bytes
  pure ({ traderId, actionCode, reserved1, broadCastMessageLength, broadCastMessage }, bytes)

@[simp] theorem encode_length (message : ControlMessageToTraderMessage) : (encode message).length = 249 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : ControlMessageToTraderMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ControlMessageToTraderMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : ControlMessageToTraderMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end ControlMessageToTraderMessage

/-- Report Header Body: 67 bytes -/
structure ReportHeaderBody where
  orgScope : Alpha 1
  reportDate : BitVec 32
  userType : BitVec 16
  brokerId : Alpha 5
  firmName : Alpha 25
  traderNumber : BitVec 32
  traderName : Alpha 26
  deriving DecidableEq, Repr

namespace ReportHeaderBody

def encode (message : ReportHeaderBody) : List UInt8 :=
  Alpha.encode message.orgScope
    ++ (encodeUInt 4 message.reportDate
    ++ (encodeUInt 2 message.userType
    ++ (Alpha.encode message.brokerId
    ++ (Alpha.encode message.firmName
    ++ (encodeUInt 4 message.traderNumber
    ++ (Alpha.encode message.traderName))))))

def decode (bytes : List UInt8) : Option (ReportHeaderBody × List UInt8) := do
  let (orgScope, bytes) ← Alpha.decode 1 bytes
  let (reportDate, bytes) ← decodeUInt 4 bytes
  let (userType, bytes) ← decodeUInt 2 bytes
  let (brokerId, bytes) ← Alpha.decode 5 bytes
  let (firmName, bytes) ← Alpha.decode 25 bytes
  let (traderNumber, bytes) ← decodeUInt 4 bytes
  let (traderName, bytes) ← Alpha.decode 26 bytes
  pure ({ orgScope, reportDate, userType, brokerId, firmName, traderNumber, traderName }, bytes)

@[simp] theorem encode_length (message : ReportHeaderBody) : (encode message).length = 67 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : ReportHeaderBody) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ReportHeaderBody) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end ReportHeaderBody

/-- Mkt Stats Data: 86 bytes -/
structure MktStatsData where
  contractDesc : ContractDesc
  marketType : BitVec 16
  openPrice : BitVec 32
  highPrice : BitVec 32
  lowPrice : BitVec 32
  closingPrice : BitVec 32
  totalQuantityTradedLong : BitVec 64
  totalValueTraded : Alpha 8
  previousClosePrice : BitVec 32
  openInterestLong : BitVec 64
  chgOpenInterest : BitVec 64
  indicator : Alpha 4
  deriving DecidableEq, Repr

namespace MktStatsData

def encode (message : MktStatsData) : List UInt8 :=
  ContractDesc.encode message.contractDesc
    ++ (encodeUInt 2 message.marketType
    ++ (encodeUInt 4 message.openPrice
    ++ (encodeUInt 4 message.highPrice
    ++ (encodeUInt 4 message.lowPrice
    ++ (encodeUInt 4 message.closingPrice
    ++ (encodeUInt 8 message.totalQuantityTradedLong
    ++ (Alpha.encode message.totalValueTraded
    ++ (encodeUInt 4 message.previousClosePrice
    ++ (encodeUInt 8 message.openInterestLong
    ++ (encodeUInt 8 message.chgOpenInterest
    ++ (Alpha.encode message.indicator)))))))))))

def decode (bytes : List UInt8) : Option (MktStatsData × List UInt8) := do
  let (contractDesc, bytes) ← ContractDesc.decode bytes
  let (marketType, bytes) ← decodeUInt 2 bytes
  let (openPrice, bytes) ← decodeUInt 4 bytes
  let (highPrice, bytes) ← decodeUInt 4 bytes
  let (lowPrice, bytes) ← decodeUInt 4 bytes
  let (closingPrice, bytes) ← decodeUInt 4 bytes
  let (totalQuantityTradedLong, bytes) ← decodeUInt 8 bytes
  let (totalValueTraded, bytes) ← Alpha.decode 8 bytes
  let (previousClosePrice, bytes) ← decodeUInt 4 bytes
  let (openInterestLong, bytes) ← decodeUInt 8 bytes
  let (chgOpenInterest, bytes) ← decodeUInt 8 bytes
  let (indicator, bytes) ← Alpha.decode 4 bytes
  pure ({ contractDesc, marketType, openPrice, highPrice, lowPrice, closingPrice, totalQuantityTradedLong, totalValueTraded, previousClosePrice, openInterestLong, chgOpenInterest, indicator }, bytes)

@[simp] theorem encode_length (message : MktStatsData) : (encode message).length = 86 := by
  unfold encode
  simp only [List.length_append, ContractDesc.encode_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : MktStatsData) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MktStatsData) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, ContractDesc.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end MktStatsData

/-- Report Statistics Body: 347 bytes -/
structure ReportStatisticsBody where
  reserved1 : Alpha 1
  numberOfRecords : BitVec 16
  mktStatsData : Exact 4 MktStatsData
  deriving DecidableEq, Repr

namespace ReportStatisticsBody

def encode (message : ReportStatisticsBody) : List UInt8 :=
  Alpha.encode message.reserved1
    ++ (encodeUInt 2 message.numberOfRecords
    ++ (encodeMany MktStatsData.encode message.mktStatsData.val))

def decode (bytes : List UInt8) : Option (ReportStatisticsBody × List UInt8) := do
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (numberOfRecords, bytes) ← decodeUInt 2 bytes
  let (mktStatsData_, bytes) ← decodeMany MktStatsData.decode 4 bytes
  if fits_mktStatsData : mktStatsData_.length = 4 then
    pure ({ reserved1, numberOfRecords, mktStatsData := ⟨mktStatsData_, fits_mktStatsData⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : ReportStatisticsBody) : (encode message).length = 347 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length, encodeMany_length_const MktStatsData.encode 86 MktStatsData.encode_length, message.mktStatsData.length_eq]

theorem encode_length_pos (message : ReportStatisticsBody) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ReportStatisticsBody) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 4 MktStatsData.encode MktStatsData.decode MktStatsData.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.mktStatsData.length_eq]
  rfl

end ReportStatisticsBody

/-- Report Trailer Body: 5 bytes -/
structure ReportTrailerBody where
  numberOfPackets : BitVec 32
  reserved1 : Alpha 1
  deriving DecidableEq, Repr

namespace ReportTrailerBody

def encode (message : ReportTrailerBody) : List UInt8 :=
  encodeUInt 4 message.numberOfPackets
    ++ (Alpha.encode message.reserved1)

def decode (bytes : List UInt8) : Option (ReportTrailerBody × List UInt8) := do
  let (numberOfPackets, bytes) ← decodeUInt 4 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  pure ({ numberOfPackets, reserved1 }, bytes)

@[simp] theorem encode_length (message : ReportTrailerBody) : (encode message).length = 5 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : ReportTrailerBody) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ReportTrailerBody) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end ReportTrailerBody

/-- Any Report Body, selected by Message Type -/
inductive ReportBody where
  | reportHeaderBody (message : ReportHeaderBody) -- "H" 0x48
  | reportHeaderBody88 (message : ReportHeaderBody) -- "X" 0x58
  | reportHeaderBody76 (message : ReportHeaderBody) -- "L" 0x4C
  | reportStatisticsBody (message : ReportStatisticsBody) -- "R" 0x52
  | reportStatisticsBody89 (message : ReportStatisticsBody) -- "Y" 0x59
  | reportStatisticsBody77 (message : ReportStatisticsBody) -- "M" 0x4D
  | reportTrailerBody (message : ReportTrailerBody) -- "T" 0x54
  | reportTrailerBody90 (message : ReportTrailerBody) -- "Z" 0x5A
  | reportTrailerBody78 (message : ReportTrailerBody) -- "N" 0x4E
  deriving DecidableEq, Repr

namespace ReportBody

/-- The Message Type each message is sent under -/
def tag : ReportBody → BitVec 8
  | .reportHeaderBody _ => 72
  | .reportHeaderBody88 _ => 88
  | .reportHeaderBody76 _ => 76
  | .reportStatisticsBody _ => 82
  | .reportStatisticsBody89 _ => 89
  | .reportStatisticsBody77 _ => 77
  | .reportTrailerBody _ => 84
  | .reportTrailerBody90 _ => 90
  | .reportTrailerBody78 _ => 78

def encode : ReportBody → List UInt8
  | .reportHeaderBody message => ReportHeaderBody.encode message
  | .reportHeaderBody88 message => ReportHeaderBody.encode message
  | .reportHeaderBody76 message => ReportHeaderBody.encode message
  | .reportStatisticsBody message => ReportStatisticsBody.encode message
  | .reportStatisticsBody89 message => ReportStatisticsBody.encode message
  | .reportStatisticsBody77 message => ReportStatisticsBody.encode message
  | .reportTrailerBody message => ReportTrailerBody.encode message
  | .reportTrailerBody90 message => ReportTrailerBody.encode message
  | .reportTrailerBody78 message => ReportTrailerBody.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : ReportBody) : (encode message).length ≤ 347 := by
  cases message with
  | reportHeaderBody inner =>
    simp only [encode, ReportHeaderBody.encode_length]
    omega
  | reportHeaderBody88 inner =>
    simp only [encode, ReportHeaderBody.encode_length]
    omega
  | reportHeaderBody76 inner =>
    simp only [encode, ReportHeaderBody.encode_length]
    omega
  | reportStatisticsBody inner =>
    simp only [encode, ReportStatisticsBody.encode_length]
    omega
  | reportStatisticsBody89 inner =>
    simp only [encode, ReportStatisticsBody.encode_length]
    omega
  | reportStatisticsBody77 inner =>
    simp only [encode, ReportStatisticsBody.encode_length]
    omega
  | reportTrailerBody inner =>
    simp only [encode, ReportTrailerBody.encode_length]
    omega
  | reportTrailerBody90 inner =>
    simp only [encode, ReportTrailerBody.encode_length]
    omega
  | reportTrailerBody78 inner =>
    simp only [encode, ReportTrailerBody.encode_length]
    omega

def decode (tag : BitVec 8) (bytes : List UInt8) : Option (ReportBody × List UInt8) :=
  if tag = 72 then (ReportHeaderBody.decode bytes).map fun (message, rest) => (.reportHeaderBody message, rest)
  else if tag = 88 then (ReportHeaderBody.decode bytes).map fun (message, rest) => (.reportHeaderBody88 message, rest)
  else if tag = 76 then (ReportHeaderBody.decode bytes).map fun (message, rest) => (.reportHeaderBody76 message, rest)
  else if tag = 82 then (ReportStatisticsBody.decode bytes).map fun (message, rest) => (.reportStatisticsBody message, rest)
  else if tag = 89 then (ReportStatisticsBody.decode bytes).map fun (message, rest) => (.reportStatisticsBody89 message, rest)
  else if tag = 77 then (ReportStatisticsBody.decode bytes).map fun (message, rest) => (.reportStatisticsBody77 message, rest)
  else if tag = 84 then (ReportTrailerBody.decode bytes).map fun (message, rest) => (.reportTrailerBody message, rest)
  else if tag = 90 then (ReportTrailerBody.decode bytes).map fun (message, rest) => (.reportTrailerBody90 message, rest)
  else if tag = 78 then (ReportTrailerBody.decode bytes).map fun (message, rest) => (.reportTrailerBody78 message, rest)
  else none

@[simp] theorem decode_encode (message : ReportBody) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end ReportBody

/-- Market Statistics Report Message -/
structure MarketStatisticsReportMessage where
  reportBody : ReportBody
  deriving DecidableEq, Repr

namespace MarketStatisticsReportMessage

def encode (message : MarketStatisticsReportMessage) : List UInt8 :=
  encodeUInt 1 (ReportBody.tag message.reportBody)
    ++ (ReportBody.encode message.reportBody)

def decode (bytes : List UInt8) : Option (MarketStatisticsReportMessage × List UInt8) := do
  let (messageType, bytes) ← decodeUInt 1 bytes
  let (reportBody, bytes) ← ReportBody.decode messageType bytes
  pure ({ reportBody }, bytes)

theorem encode_length_pos (message : MarketStatisticsReportMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketStatisticsReportMessage) : (encode message).length ≤ 348 := by
  unfold encode
  cases message.reportBody with
  | reportHeaderBody inner =>
    simp only [ReportBody.encode, List.length_append, encodeUInt_length, ReportHeaderBody.encode_length]
    omega
  | reportHeaderBody88 inner =>
    simp only [ReportBody.encode, List.length_append, encodeUInt_length, ReportHeaderBody.encode_length]
    omega
  | reportHeaderBody76 inner =>
    simp only [ReportBody.encode, List.length_append, encodeUInt_length, ReportHeaderBody.encode_length]
    omega
  | reportStatisticsBody inner =>
    simp only [ReportBody.encode, List.length_append, encodeUInt_length, ReportStatisticsBody.encode_length]
    omega
  | reportStatisticsBody89 inner =>
    simp only [ReportBody.encode, List.length_append, encodeUInt_length, ReportStatisticsBody.encode_length]
    omega
  | reportStatisticsBody77 inner =>
    simp only [ReportBody.encode, List.length_append, encodeUInt_length, ReportStatisticsBody.encode_length]
    omega
  | reportTrailerBody inner =>
    simp only [ReportBody.encode, List.length_append, encodeUInt_length, ReportTrailerBody.encode_length]
    omega
  | reportTrailerBody90 inner =>
    simp only [ReportBody.encode, List.length_append, encodeUInt_length, ReportTrailerBody.encode_length]
    omega
  | reportTrailerBody78 inner =>
    simp only [ReportBody.encode, List.length_append, encodeUInt_length, ReportTrailerBody.encode_length]
    omega

@[simp] theorem decode_encode (message : MarketStatisticsReportMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [ReportBody.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : MarketStatisticsReportMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end MarketStatisticsReportMessage

/-- Enhncd Mkt Stats Data: 82 bytes -/
structure EnhncdMktStatsData where
  contractDesc : ContractDesc
  marketType : BitVec 16
  openPrice : BitVec 32
  highPrice : BitVec 32
  lowPrice : BitVec 32
  closingPrice : BitVec 32
  totalQuantityTradedShort : BitVec 32
  totalValueTraded : Alpha 8
  previousClosePrice : BitVec 32
  openInterestLong : BitVec 64
  chgOpenInterest : BitVec 64
  indicator : Alpha 4
  deriving DecidableEq, Repr

namespace EnhncdMktStatsData

def encode (message : EnhncdMktStatsData) : List UInt8 :=
  ContractDesc.encode message.contractDesc
    ++ (encodeUInt 2 message.marketType
    ++ (encodeUInt 4 message.openPrice
    ++ (encodeUInt 4 message.highPrice
    ++ (encodeUInt 4 message.lowPrice
    ++ (encodeUInt 4 message.closingPrice
    ++ (encodeUInt 4 message.totalQuantityTradedShort
    ++ (Alpha.encode message.totalValueTraded
    ++ (encodeUInt 4 message.previousClosePrice
    ++ (encodeUInt 8 message.openInterestLong
    ++ (encodeUInt 8 message.chgOpenInterest
    ++ (Alpha.encode message.indicator)))))))))))

def decode (bytes : List UInt8) : Option (EnhncdMktStatsData × List UInt8) := do
  let (contractDesc, bytes) ← ContractDesc.decode bytes
  let (marketType, bytes) ← decodeUInt 2 bytes
  let (openPrice, bytes) ← decodeUInt 4 bytes
  let (highPrice, bytes) ← decodeUInt 4 bytes
  let (lowPrice, bytes) ← decodeUInt 4 bytes
  let (closingPrice, bytes) ← decodeUInt 4 bytes
  let (totalQuantityTradedShort, bytes) ← decodeUInt 4 bytes
  let (totalValueTraded, bytes) ← Alpha.decode 8 bytes
  let (previousClosePrice, bytes) ← decodeUInt 4 bytes
  let (openInterestLong, bytes) ← decodeUInt 8 bytes
  let (chgOpenInterest, bytes) ← decodeUInt 8 bytes
  let (indicator, bytes) ← Alpha.decode 4 bytes
  pure ({ contractDesc, marketType, openPrice, highPrice, lowPrice, closingPrice, totalQuantityTradedShort, totalValueTraded, previousClosePrice, openInterestLong, chgOpenInterest, indicator }, bytes)

@[simp] theorem encode_length (message : EnhncdMktStatsData) : (encode message).length = 82 := by
  unfold encode
  simp only [List.length_append, ContractDesc.encode_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : EnhncdMktStatsData) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : EnhncdMktStatsData) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, ContractDesc.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end EnhncdMktStatsData

/-- Enhanced Market Statistics Report Message: 332 bytes -/
structure EnhancedMarketStatisticsReportMessage where
  messageType : Alpha 1
  reserved1 : Alpha 1
  numberOfRecords : BitVec 16
  enhncdMktStatsData : Exact 4 EnhncdMktStatsData
  deriving DecidableEq, Repr

namespace EnhancedMarketStatisticsReportMessage

def encode (message : EnhancedMarketStatisticsReportMessage) : List UInt8 :=
  Alpha.encode message.messageType
    ++ (Alpha.encode message.reserved1
    ++ (encodeUInt 2 message.numberOfRecords
    ++ (encodeMany EnhncdMktStatsData.encode message.enhncdMktStatsData.val)))

def decode (bytes : List UInt8) : Option (EnhancedMarketStatisticsReportMessage × List UInt8) := do
  let (messageType, bytes) ← Alpha.decode 1 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (numberOfRecords, bytes) ← decodeUInt 2 bytes
  let (enhncdMktStatsData_, bytes) ← decodeMany EnhncdMktStatsData.decode 4 bytes
  if fits_enhncdMktStatsData : enhncdMktStatsData_.length = 4 then
    pure ({ messageType, reserved1, numberOfRecords, enhncdMktStatsData := ⟨enhncdMktStatsData_, fits_enhncdMktStatsData⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : EnhancedMarketStatisticsReportMessage) : (encode message).length = 332 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length, encodeMany_length_const EnhncdMktStatsData.encode 82 EnhncdMktStatsData.encode_length, message.enhncdMktStatsData.length_eq]

theorem encode_length_pos (message : EnhancedMarketStatisticsReportMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : EnhancedMarketStatisticsReportMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 4 EnhncdMktStatsData.encode EnhncdMktStatsData.decode EnhncdMktStatsData.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.enhncdMktStatsData.length_eq]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : EnhancedMarketStatisticsReportMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end EnhancedMarketStatisticsReportMessage

/-- Mkt Index: 10 bytes -/
structure MktIndex where
  marketOpeningIndex : BitVec 16
  marketHighIndex : BitVec 16
  marketLowIndex : BitVec 16
  marketClosingIndex : BitVec 16
  marketStartIndex : BitVec 16
  deriving DecidableEq, Repr

namespace MktIndex

def encode (message : MktIndex) : List UInt8 :=
  encodeUInt 2 message.marketOpeningIndex
    ++ (encodeUInt 2 message.marketHighIndex
    ++ (encodeUInt 2 message.marketLowIndex
    ++ (encodeUInt 2 message.marketClosingIndex
    ++ (encodeUInt 2 message.marketStartIndex))))

def decode (bytes : List UInt8) : Option (MktIndex × List UInt8) := do
  let (marketOpeningIndex, bytes) ← decodeUInt 2 bytes
  let (marketHighIndex, bytes) ← decodeUInt 2 bytes
  let (marketLowIndex, bytes) ← decodeUInt 2 bytes
  let (marketClosingIndex, bytes) ← decodeUInt 2 bytes
  let (marketStartIndex, bytes) ← decodeUInt 2 bytes
  pure ({ marketOpeningIndex, marketHighIndex, marketLowIndex, marketClosingIndex, marketStartIndex }, bytes)

@[simp] theorem encode_length (message : MktIndex) : (encode message).length = 10 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]

theorem encode_length_pos (message : MktIndex) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MktIndex) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end MktIndex

/-- Market Index Report Message: 26 bytes -/
structure MarketIndexReportMessage where
  messageType : Alpha 1
  indexName : Alpha 15
  mktIndex : MktIndex
  deriving DecidableEq, Repr

namespace MarketIndexReportMessage

def encode (message : MarketIndexReportMessage) : List UInt8 :=
  Alpha.encode message.messageType
    ++ (Alpha.encode message.indexName
    ++ (MktIndex.encode message.mktIndex))

def decode (bytes : List UInt8) : Option (MarketIndexReportMessage × List UInt8) := do
  let (messageType, bytes) ← Alpha.decode 1 bytes
  let (indexName, bytes) ← Alpha.decode 15 bytes
  let (mktIndex, bytes) ← MktIndex.decode bytes
  pure ({ messageType, indexName, mktIndex }, bytes)

@[simp] theorem encode_length (message : MarketIndexReportMessage) : (encode message).length = 26 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, MktIndex.encode_length]

theorem encode_length_pos (message : MarketIndexReportMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketIndexReportMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [MktIndex.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : MarketIndexReportMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end MarketIndexReportMessage

/-- Industry Index: 35 bytes -/
structure IndustryIndex where
  industryName : Alpha 15
  opening : BitVec 32
  high : BitVec 32
  low : BitVec 32
  closing : BitVec 32
  start : BitVec 32
  deriving DecidableEq, Repr

namespace IndustryIndex

def encode (message : IndustryIndex) : List UInt8 :=
  Alpha.encode message.industryName
    ++ (encodeUInt 4 message.opening
    ++ (encodeUInt 4 message.high
    ++ (encodeUInt 4 message.low
    ++ (encodeUInt 4 message.closing
    ++ (encodeUInt 4 message.start)))))

def decode (bytes : List UInt8) : Option (IndustryIndex × List UInt8) := do
  let (industryName, bytes) ← Alpha.decode 15 bytes
  let (opening, bytes) ← decodeUInt 4 bytes
  let (high, bytes) ← decodeUInt 4 bytes
  let (low, bytes) ← decodeUInt 4 bytes
  let (closing, bytes) ← decodeUInt 4 bytes
  let (start, bytes) ← decodeUInt 4 bytes
  pure ({ industryName, opening, high, low, closing, start }, bytes)

@[simp] theorem encode_length (message : IndustryIndex) : (encode message).length = 35 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : IndustryIndex) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : IndustryIndex) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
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
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end IndustryIndex

/-- Industry Index Report Message: 354 bytes -/
structure IndustryIndexReportMessage where
  messageType : Alpha 1
  reserved1 : Alpha 1
  numberOfIndustryRecords : BitVec 16
  industryIndex : Exact 10 IndustryIndex
  deriving DecidableEq, Repr

namespace IndustryIndexReportMessage

def encode (message : IndustryIndexReportMessage) : List UInt8 :=
  Alpha.encode message.messageType
    ++ (Alpha.encode message.reserved1
    ++ (encodeUInt 2 message.numberOfIndustryRecords
    ++ (encodeMany IndustryIndex.encode message.industryIndex.val)))

def decode (bytes : List UInt8) : Option (IndustryIndexReportMessage × List UInt8) := do
  let (messageType, bytes) ← Alpha.decode 1 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (numberOfIndustryRecords, bytes) ← decodeUInt 2 bytes
  let (industryIndex_, bytes) ← decodeMany IndustryIndex.decode 10 bytes
  if fits_industryIndex : industryIndex_.length = 10 then
    pure ({ messageType, reserved1, numberOfIndustryRecords, industryIndex := ⟨industryIndex_, fits_industryIndex⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : IndustryIndexReportMessage) : (encode message).length = 354 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length, encodeMany_length_const IndustryIndex.encode 35 IndustryIndex.encode_length, message.industryIndex.length_eq]

theorem encode_length_pos (message : IndustryIndexReportMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : IndustryIndexReportMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 10 IndustryIndex.encode IndustryIndex.decode IndustryIndex.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.industryIndex.length_eq]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : IndustryIndexReportMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end IndustryIndexReportMessage

/-- Index Data: 19 bytes -/
structure IndexData where
  sectorName : Alpha 15
  indexValue : BitVec 32
  deriving DecidableEq, Repr

namespace IndexData

def encode (message : IndexData) : List UInt8 :=
  Alpha.encode message.sectorName
    ++ (encodeUInt 4 message.indexValue)

def decode (bytes : List UInt8) : Option (IndexData × List UInt8) := do
  let (sectorName, bytes) ← Alpha.decode 15 bytes
  let (indexValue, bytes) ← decodeUInt 4 bytes
  pure ({ sectorName, indexValue }, bytes)

@[simp] theorem encode_length (message : IndexData) : (encode message).length = 19 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : IndexData) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : IndexData) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end IndexData

/-- Sector Index Report Message: 208 bytes -/
structure SectorIndexReportMessage where
  messageType : Alpha 1
  industryName : Alpha 15
  numberOfIndustryRecords : BitVec 16
  indexData : Exact 10 IndexData
  deriving DecidableEq, Repr

namespace SectorIndexReportMessage

def encode (message : SectorIndexReportMessage) : List UInt8 :=
  Alpha.encode message.messageType
    ++ (Alpha.encode message.industryName
    ++ (encodeUInt 2 message.numberOfIndustryRecords
    ++ (encodeMany IndexData.encode message.indexData.val)))

def decode (bytes : List UInt8) : Option (SectorIndexReportMessage × List UInt8) := do
  let (messageType, bytes) ← Alpha.decode 1 bytes
  let (industryName, bytes) ← Alpha.decode 15 bytes
  let (numberOfIndustryRecords, bytes) ← decodeUInt 2 bytes
  let (indexData_, bytes) ← decodeMany IndexData.decode 10 bytes
  if fits_indexData : indexData_.length = 10 then
    pure ({ messageType, industryName, numberOfIndustryRecords, indexData := ⟨indexData_, fits_indexData⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : SectorIndexReportMessage) : (encode message).length = 208 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length, encodeMany_length_const IndexData.encode 19 IndexData.encode_length, message.indexData.length_eq]

theorem encode_length_pos (message : SectorIndexReportMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SectorIndexReportMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 10 IndexData.encode IndexData.decode IndexData.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.indexData.length_eq]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : SectorIndexReportMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end SectorIndexReportMessage

/-- Spread Report Header Body: 67 bytes -/
structure SpreadReportHeaderBody where
  orgScope : Alpha 1
  reportDate : BitVec 32
  userType : BitVec 16
  brokerNumber : Alpha 5
  brokerName : Alpha 25
  traderNumber : BitVec 32
  traderName : Alpha 26
  deriving DecidableEq, Repr

namespace SpreadReportHeaderBody

def encode (message : SpreadReportHeaderBody) : List UInt8 :=
  Alpha.encode message.orgScope
    ++ (encodeUInt 4 message.reportDate
    ++ (encodeUInt 2 message.userType
    ++ (Alpha.encode message.brokerNumber
    ++ (Alpha.encode message.brokerName
    ++ (encodeUInt 4 message.traderNumber
    ++ (Alpha.encode message.traderName))))))

def decode (bytes : List UInt8) : Option (SpreadReportHeaderBody × List UInt8) := do
  let (orgScope, bytes) ← Alpha.decode 1 bytes
  let (reportDate, bytes) ← decodeUInt 4 bytes
  let (userType, bytes) ← decodeUInt 2 bytes
  let (brokerNumber, bytes) ← Alpha.decode 5 bytes
  let (brokerName, bytes) ← Alpha.decode 25 bytes
  let (traderNumber, bytes) ← decodeUInt 4 bytes
  let (traderName, bytes) ← Alpha.decode 26 bytes
  pure ({ orgScope, reportDate, userType, brokerNumber, brokerName, traderNumber, traderName }, bytes)

@[simp] theorem encode_length (message : SpreadReportHeaderBody) : (encode message).length = 67 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : SpreadReportHeaderBody) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SpreadReportHeaderBody) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end SpreadReportHeaderBody

/-- Spd Stats Data: 78 bytes -/
structure SpdStatsData where
  marketType : BitVec 16
  instrumentname1 : Alpha 6
  symbol1 : Alpha 10
  expirydate1 : BitVec 32
  strikeprice1 : BitVec 32
  optiontype1 : Alpha 2
  calevel1 : BitVec 16
  instrumentname2 : Alpha 6
  symbol2 : Alpha 10
  expirydate2 : BitVec 32
  strikeprice2 : BitVec 32
  optiontype2 : Alpha 2
  calevel2 : BitVec 16
  openpd : BitVec 32
  hipd : BitVec 32
  lowpd : BitVec 32
  lasttradedpd : BitVec 32
  noofcontractstraded : BitVec 32
  deriving DecidableEq, Repr

namespace SpdStatsData

def encode (message : SpdStatsData) : List UInt8 :=
  encodeUInt 2 message.marketType
    ++ (Alpha.encode message.instrumentname1
    ++ (Alpha.encode message.symbol1
    ++ (encodeUInt 4 message.expirydate1
    ++ (encodeUInt 4 message.strikeprice1
    ++ (Alpha.encode message.optiontype1
    ++ (encodeUInt 2 message.calevel1
    ++ (Alpha.encode message.instrumentname2
    ++ (Alpha.encode message.symbol2
    ++ (encodeUInt 4 message.expirydate2
    ++ (encodeUInt 4 message.strikeprice2
    ++ (Alpha.encode message.optiontype2
    ++ (encodeUInt 2 message.calevel2
    ++ (encodeUInt 4 message.openpd
    ++ (encodeUInt 4 message.hipd
    ++ (encodeUInt 4 message.lowpd
    ++ (encodeUInt 4 message.lasttradedpd
    ++ (encodeUInt 4 message.noofcontractstraded)))))))))))))))))

def decode (bytes : List UInt8) : Option (SpdStatsData × List UInt8) := do
  let (marketType, bytes) ← decodeUInt 2 bytes
  let (instrumentname1, bytes) ← Alpha.decode 6 bytes
  let (symbol1, bytes) ← Alpha.decode 10 bytes
  let (expirydate1, bytes) ← decodeUInt 4 bytes
  let (strikeprice1, bytes) ← decodeUInt 4 bytes
  let (optiontype1, bytes) ← Alpha.decode 2 bytes
  let (calevel1, bytes) ← decodeUInt 2 bytes
  let (instrumentname2, bytes) ← Alpha.decode 6 bytes
  let (symbol2, bytes) ← Alpha.decode 10 bytes
  let (expirydate2, bytes) ← decodeUInt 4 bytes
  let (strikeprice2, bytes) ← decodeUInt 4 bytes
  let (optiontype2, bytes) ← Alpha.decode 2 bytes
  let (calevel2, bytes) ← decodeUInt 2 bytes
  let (openpd, bytes) ← decodeUInt 4 bytes
  let (hipd, bytes) ← decodeUInt 4 bytes
  let (lowpd, bytes) ← decodeUInt 4 bytes
  let (lasttradedpd, bytes) ← decodeUInt 4 bytes
  let (noofcontractstraded, bytes) ← decodeUInt 4 bytes
  pure ({ marketType, instrumentname1, symbol1, expirydate1, strikeprice1, optiontype1, calevel1, instrumentname2, symbol2, expirydate2, strikeprice2, optiontype2, calevel2, openpd, hipd, lowpd, lasttradedpd, noofcontractstraded }, bytes)

@[simp] theorem encode_length (message : SpdStatsData) : (encode message).length = 78 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : SpdStatsData) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SpdStatsData) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end SpdStatsData

/-- Spread Report Statistics Body: 237 bytes -/
structure SpreadReportStatisticsBody where
  reserved1 : Alpha 1
  noOfRecords : BitVec 16
  spdStatsData : Exact 3 SpdStatsData
  deriving DecidableEq, Repr

namespace SpreadReportStatisticsBody

def encode (message : SpreadReportStatisticsBody) : List UInt8 :=
  Alpha.encode message.reserved1
    ++ (encodeUInt 2 message.noOfRecords
    ++ (encodeMany SpdStatsData.encode message.spdStatsData.val))

def decode (bytes : List UInt8) : Option (SpreadReportStatisticsBody × List UInt8) := do
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (noOfRecords, bytes) ← decodeUInt 2 bytes
  let (spdStatsData_, bytes) ← decodeMany SpdStatsData.decode 3 bytes
  if fits_spdStatsData : spdStatsData_.length = 3 then
    pure ({ reserved1, noOfRecords, spdStatsData := ⟨spdStatsData_, fits_spdStatsData⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : SpreadReportStatisticsBody) : (encode message).length = 237 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length, encodeMany_length_const SpdStatsData.encode 78 SpdStatsData.encode_length, message.spdStatsData.length_eq]

theorem encode_length_pos (message : SpreadReportStatisticsBody) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SpreadReportStatisticsBody) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 3 SpdStatsData.encode SpdStatsData.decode SpdStatsData.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.spdStatsData.length_eq]
  rfl

end SpreadReportStatisticsBody

/-- Any Spread Report Body, selected by Message Type -/
inductive SpreadReportBody where
  | spreadReportHeaderBody (message : SpreadReportHeaderBody) -- "H" 0x48
  | spreadReportHeaderBody88 (message : SpreadReportHeaderBody) -- "X" 0x58
  | spreadReportHeaderBody76 (message : SpreadReportHeaderBody) -- "L" 0x4C
  | spreadReportStatisticsBody (message : SpreadReportStatisticsBody) -- "R" 0x52
  | spreadReportStatisticsBody89 (message : SpreadReportStatisticsBody) -- "Y" 0x59
  | spreadReportStatisticsBody77 (message : SpreadReportStatisticsBody) -- "M" 0x4D
  | reportTrailerBody (message : ReportTrailerBody) -- "T" 0x54
  | reportTrailerBody90 (message : ReportTrailerBody) -- "Z" 0x5A
  | reportTrailerBody78 (message : ReportTrailerBody) -- "N" 0x4E
  deriving DecidableEq, Repr

namespace SpreadReportBody

/-- The Message Type each message is sent under -/
def tag : SpreadReportBody → BitVec 8
  | .spreadReportHeaderBody _ => 72
  | .spreadReportHeaderBody88 _ => 88
  | .spreadReportHeaderBody76 _ => 76
  | .spreadReportStatisticsBody _ => 82
  | .spreadReportStatisticsBody89 _ => 89
  | .spreadReportStatisticsBody77 _ => 77
  | .reportTrailerBody _ => 84
  | .reportTrailerBody90 _ => 90
  | .reportTrailerBody78 _ => 78

def encode : SpreadReportBody → List UInt8
  | .spreadReportHeaderBody message => SpreadReportHeaderBody.encode message
  | .spreadReportHeaderBody88 message => SpreadReportHeaderBody.encode message
  | .spreadReportHeaderBody76 message => SpreadReportHeaderBody.encode message
  | .spreadReportStatisticsBody message => SpreadReportStatisticsBody.encode message
  | .spreadReportStatisticsBody89 message => SpreadReportStatisticsBody.encode message
  | .spreadReportStatisticsBody77 message => SpreadReportStatisticsBody.encode message
  | .reportTrailerBody message => ReportTrailerBody.encode message
  | .reportTrailerBody90 message => ReportTrailerBody.encode message
  | .reportTrailerBody78 message => ReportTrailerBody.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : SpreadReportBody) : (encode message).length ≤ 237 := by
  cases message with
  | spreadReportHeaderBody inner =>
    simp only [encode, SpreadReportHeaderBody.encode_length]
    omega
  | spreadReportHeaderBody88 inner =>
    simp only [encode, SpreadReportHeaderBody.encode_length]
    omega
  | spreadReportHeaderBody76 inner =>
    simp only [encode, SpreadReportHeaderBody.encode_length]
    omega
  | spreadReportStatisticsBody inner =>
    simp only [encode, SpreadReportStatisticsBody.encode_length]
    omega
  | spreadReportStatisticsBody89 inner =>
    simp only [encode, SpreadReportStatisticsBody.encode_length]
    omega
  | spreadReportStatisticsBody77 inner =>
    simp only [encode, SpreadReportStatisticsBody.encode_length]
    omega
  | reportTrailerBody inner =>
    simp only [encode, ReportTrailerBody.encode_length]
    omega
  | reportTrailerBody90 inner =>
    simp only [encode, ReportTrailerBody.encode_length]
    omega
  | reportTrailerBody78 inner =>
    simp only [encode, ReportTrailerBody.encode_length]
    omega

def decode (tag : BitVec 8) (bytes : List UInt8) : Option (SpreadReportBody × List UInt8) :=
  if tag = 72 then (SpreadReportHeaderBody.decode bytes).map fun (message, rest) => (.spreadReportHeaderBody message, rest)
  else if tag = 88 then (SpreadReportHeaderBody.decode bytes).map fun (message, rest) => (.spreadReportHeaderBody88 message, rest)
  else if tag = 76 then (SpreadReportHeaderBody.decode bytes).map fun (message, rest) => (.spreadReportHeaderBody76 message, rest)
  else if tag = 82 then (SpreadReportStatisticsBody.decode bytes).map fun (message, rest) => (.spreadReportStatisticsBody message, rest)
  else if tag = 89 then (SpreadReportStatisticsBody.decode bytes).map fun (message, rest) => (.spreadReportStatisticsBody89 message, rest)
  else if tag = 77 then (SpreadReportStatisticsBody.decode bytes).map fun (message, rest) => (.spreadReportStatisticsBody77 message, rest)
  else if tag = 84 then (ReportTrailerBody.decode bytes).map fun (message, rest) => (.reportTrailerBody message, rest)
  else if tag = 90 then (ReportTrailerBody.decode bytes).map fun (message, rest) => (.reportTrailerBody90 message, rest)
  else if tag = 78 then (ReportTrailerBody.decode bytes).map fun (message, rest) => (.reportTrailerBody78 message, rest)
  else none

@[simp] theorem decode_encode (message : SpreadReportBody) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end SpreadReportBody

/-- Spread Bhavcopy Message -/
structure SpreadBhavcopyMessage where
  spreadReportBody : SpreadReportBody
  deriving DecidableEq, Repr

namespace SpreadBhavcopyMessage

def encode (message : SpreadBhavcopyMessage) : List UInt8 :=
  encodeUInt 1 (SpreadReportBody.tag message.spreadReportBody)
    ++ (SpreadReportBody.encode message.spreadReportBody)

def decode (bytes : List UInt8) : Option (SpreadBhavcopyMessage × List UInt8) := do
  let (messageType, bytes) ← decodeUInt 1 bytes
  let (spreadReportBody, bytes) ← SpreadReportBody.decode messageType bytes
  pure ({ spreadReportBody }, bytes)

theorem encode_length_pos (message : SpreadBhavcopyMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SpreadBhavcopyMessage) : (encode message).length ≤ 238 := by
  unfold encode
  cases message.spreadReportBody with
  | spreadReportHeaderBody inner =>
    simp only [SpreadReportBody.encode, List.length_append, encodeUInt_length, SpreadReportHeaderBody.encode_length]
    omega
  | spreadReportHeaderBody88 inner =>
    simp only [SpreadReportBody.encode, List.length_append, encodeUInt_length, SpreadReportHeaderBody.encode_length]
    omega
  | spreadReportHeaderBody76 inner =>
    simp only [SpreadReportBody.encode, List.length_append, encodeUInt_length, SpreadReportHeaderBody.encode_length]
    omega
  | spreadReportStatisticsBody inner =>
    simp only [SpreadReportBody.encode, List.length_append, encodeUInt_length, SpreadReportStatisticsBody.encode_length]
    omega
  | spreadReportStatisticsBody89 inner =>
    simp only [SpreadReportBody.encode, List.length_append, encodeUInt_length, SpreadReportStatisticsBody.encode_length]
    omega
  | spreadReportStatisticsBody77 inner =>
    simp only [SpreadReportBody.encode, List.length_append, encodeUInt_length, SpreadReportStatisticsBody.encode_length]
    omega
  | reportTrailerBody inner =>
    simp only [SpreadReportBody.encode, List.length_append, encodeUInt_length, ReportTrailerBody.encode_length]
    omega
  | reportTrailerBody90 inner =>
    simp only [SpreadReportBody.encode, List.length_append, encodeUInt_length, ReportTrailerBody.encode_length]
    omega
  | reportTrailerBody78 inner =>
    simp only [SpreadReportBody.encode, List.length_append, encodeUInt_length, ReportTrailerBody.encode_length]
    omega

@[simp] theorem decode_encode (message : SpreadBhavcopyMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [SpreadReportBody.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : SpreadBhavcopyMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end SpreadBhavcopyMessage

/-- Index Details: 98 bytes -/
structure IndexDetails where
  token : BitVec 32
  name : Alpha 50
  open_ : BitVec 32
  high : BitVec 32
  low : BitVec 32
  last : BitVec 32
  close : BitVec 32
  prevClose : BitVec 32
  lifeHigh : BitVec 32
  lifeLow : BitVec 32
  filler4 : Alpha 4
  filler2 : Alpha 4
  filler3 : Alpha 4
  deriving DecidableEq, Repr

namespace IndexDetails

def encode (message : IndexDetails) : List UInt8 :=
  encodeUInt 4 message.token
    ++ (Alpha.encode message.name
    ++ (encodeUInt 4 message.open_
    ++ (encodeUInt 4 message.high
    ++ (encodeUInt 4 message.low
    ++ (encodeUInt 4 message.last
    ++ (encodeUInt 4 message.close
    ++ (encodeUInt 4 message.prevClose
    ++ (encodeUInt 4 message.lifeHigh
    ++ (encodeUInt 4 message.lifeLow
    ++ (Alpha.encode message.filler4
    ++ (Alpha.encode message.filler2
    ++ (Alpha.encode message.filler3))))))))))))

def decode (bytes : List UInt8) : Option (IndexDetails × List UInt8) := do
  let (token, bytes) ← decodeUInt 4 bytes
  let (name, bytes) ← Alpha.decode 50 bytes
  let (open_, bytes) ← decodeUInt 4 bytes
  let (high, bytes) ← decodeUInt 4 bytes
  let (low, bytes) ← decodeUInt 4 bytes
  let (last, bytes) ← decodeUInt 4 bytes
  let (close, bytes) ← decodeUInt 4 bytes
  let (prevClose, bytes) ← decodeUInt 4 bytes
  let (lifeHigh, bytes) ← decodeUInt 4 bytes
  let (lifeLow, bytes) ← decodeUInt 4 bytes
  let (filler4, bytes) ← Alpha.decode 4 bytes
  let (filler2, bytes) ← Alpha.decode 4 bytes
  let (filler3, bytes) ← Alpha.decode 4 bytes
  pure ({ token, name, open_, high, low, last, close, prevClose, lifeHigh, lifeLow, filler4, filler2, filler3 }, bytes)

@[simp] theorem encode_length (message : IndexDetails) : (encode message).length = 98 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : IndexDetails) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : IndexDetails) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end IndexDetails

/-- Global Indices Message: 98 bytes -/
structure GlobalIndicesMessage where
  indexDetails : IndexDetails
  deriving DecidableEq, Repr

namespace GlobalIndicesMessage

def encode (message : GlobalIndicesMessage) : List UInt8 :=
  IndexDetails.encode message.indexDetails

def decode (bytes : List UInt8) : Option (GlobalIndicesMessage × List UInt8) := do
  let (indexDetails, bytes) ← IndexDetails.decode bytes
  pure ({ indexDetails }, bytes)

@[simp] theorem encode_length (message : GlobalIndicesMessage) : (encode message).length = 98 := by
  unfold encode
  simp only [IndexDetails.encode_length]

theorem encode_length_pos (message : GlobalIndicesMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : GlobalIndicesMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [IndexDetails.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : GlobalIndicesMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end GlobalIndicesMessage

/-- Contracts Details: 122 bytes -/
structure ContractsDetails where
  token : BitVec 32
  nseSymbol : Alpha 16
  instrumentName : Alpha 6
  expDay : BitVec 16
  expMonth : BitVec 16
  expYear : BitVec 16
  optionType : Alpha 2
  strikePrice : BitVec 32
  bidPrice : BitVec 32
  askPrice : BitVec 32
  bidSize : Alpha 8
  askSize : Alpha 8
  open_ : BitVec 32
  high : BitVec 32
  low : BitVec 32
  last : BitVec 32
  close : BitVec 32
  prevClose : BitVec 32
  limitHigh : BitVec 32
  limitLow : BitVec 32
  totalTrades : Alpha 8
  openInterestDouble : Alpha 8
  filler4 : Alpha 4
  filler2 : Alpha 4
  filler3 : Alpha 4
  deriving DecidableEq, Repr

namespace ContractsDetails

def encode (message : ContractsDetails) : List UInt8 :=
  encodeUInt 4 message.token
    ++ (Alpha.encode message.nseSymbol
    ++ (Alpha.encode message.instrumentName
    ++ (encodeUInt 2 message.expDay
    ++ (encodeUInt 2 message.expMonth
    ++ (encodeUInt 2 message.expYear
    ++ (Alpha.encode message.optionType
    ++ (encodeUInt 4 message.strikePrice
    ++ (encodeUInt 4 message.bidPrice
    ++ (encodeUInt 4 message.askPrice
    ++ (Alpha.encode message.bidSize
    ++ (Alpha.encode message.askSize
    ++ (encodeUInt 4 message.open_
    ++ (encodeUInt 4 message.high
    ++ (encodeUInt 4 message.low
    ++ (encodeUInt 4 message.last
    ++ (encodeUInt 4 message.close
    ++ (encodeUInt 4 message.prevClose
    ++ (encodeUInt 4 message.limitHigh
    ++ (encodeUInt 4 message.limitLow
    ++ (Alpha.encode message.totalTrades
    ++ (Alpha.encode message.openInterestDouble
    ++ (Alpha.encode message.filler4
    ++ (Alpha.encode message.filler2
    ++ (Alpha.encode message.filler3))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (ContractsDetails × List UInt8) := do
  let (token, bytes) ← decodeUInt 4 bytes
  let (nseSymbol, bytes) ← Alpha.decode 16 bytes
  let (instrumentName, bytes) ← Alpha.decode 6 bytes
  let (expDay, bytes) ← decodeUInt 2 bytes
  let (expMonth, bytes) ← decodeUInt 2 bytes
  let (expYear, bytes) ← decodeUInt 2 bytes
  let (optionType, bytes) ← Alpha.decode 2 bytes
  let (strikePrice, bytes) ← decodeUInt 4 bytes
  let (bidPrice, bytes) ← decodeUInt 4 bytes
  let (askPrice, bytes) ← decodeUInt 4 bytes
  let (bidSize, bytes) ← Alpha.decode 8 bytes
  let (askSize, bytes) ← Alpha.decode 8 bytes
  let (open_, bytes) ← decodeUInt 4 bytes
  let (high, bytes) ← decodeUInt 4 bytes
  let (low, bytes) ← decodeUInt 4 bytes
  let (last, bytes) ← decodeUInt 4 bytes
  let (close, bytes) ← decodeUInt 4 bytes
  let (prevClose, bytes) ← decodeUInt 4 bytes
  let (limitHigh, bytes) ← decodeUInt 4 bytes
  let (limitLow, bytes) ← decodeUInt 4 bytes
  let (totalTrades, bytes) ← Alpha.decode 8 bytes
  let (openInterestDouble, bytes) ← Alpha.decode 8 bytes
  let (filler4, bytes) ← Alpha.decode 4 bytes
  let (filler2, bytes) ← Alpha.decode 4 bytes
  let (filler3, bytes) ← Alpha.decode 4 bytes
  pure ({ token, nseSymbol, instrumentName, expDay, expMonth, expYear, optionType, strikePrice, bidPrice, askPrice, bidSize, askSize, open_, high, low, last, close, prevClose, limitHigh, limitLow, totalTrades, openInterestDouble, filler4, filler2, filler3 }, bytes)

@[simp] theorem encode_length (message : ContractsDetails) : (encode message).length = 122 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : ContractsDetails) : (encode message).length > 0 := by
  rw [encode_length]
  decide

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : ContractsDetails) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end ContractsDetails

/-- Global Contracts Message: 122 bytes -/
structure GlobalContractsMessage where
  contractsDetails : ContractsDetails
  deriving DecidableEq, Repr

namespace GlobalContractsMessage

def encode (message : GlobalContractsMessage) : List UInt8 :=
  ContractsDetails.encode message.contractsDetails

def decode (bytes : List UInt8) : Option (GlobalContractsMessage × List UInt8) := do
  let (contractsDetails, bytes) ← ContractsDetails.decode bytes
  pure ({ contractsDetails }, bytes)

@[simp] theorem encode_length (message : GlobalContractsMessage) : (encode message).length = 122 := by
  unfold encode
  simp only [ContractsDetails.encode_length]

theorem encode_length_pos (message : GlobalContractsMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : GlobalContractsMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [ContractsDetails.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : GlobalContractsMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end GlobalContractsMessage

/-- Secure Box Registration Response Out Message: 0 bytes -/
structure SecureBoxRegistrationResponseOutMessage where
  deriving DecidableEq, Repr

namespace SecureBoxRegistrationResponseOutMessage

def encode (_ : SecureBoxRegistrationResponseOutMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (SecureBoxRegistrationResponseOutMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : SecureBoxRegistrationResponseOutMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : SecureBoxRegistrationResponseOutMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : SecureBoxRegistrationResponseOutMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end SecureBoxRegistrationResponseOutMessage

/-- Box Sign On Request Out Message: 12 bytes -/
structure BoxSignOnRequestOutMessage where
  boxId : BitVec 16
  reserved10 : Alpha 10
  deriving DecidableEq, Repr

namespace BoxSignOnRequestOutMessage

def encode (message : BoxSignOnRequestOutMessage) : List UInt8 :=
  encodeUInt 2 message.boxId
    ++ (Alpha.encode message.reserved10)

def decode (bytes : List UInt8) : Option (BoxSignOnRequestOutMessage × List UInt8) := do
  let (boxId, bytes) ← decodeUInt 2 bytes
  let (reserved10, bytes) ← Alpha.decode 10 bytes
  pure ({ boxId, reserved10 }, bytes)

@[simp] theorem encode_length (message : BoxSignOnRequestOutMessage) : (encode message).length = 12 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : BoxSignOnRequestOutMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : BoxSignOnRequestOutMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : BoxSignOnRequestOutMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end BoxSignOnRequestOutMessage

/-- Contingency Broadcast Message: 204 bytes -/
structure ContingencyBroadcastMessage where
  streamNumber : BitVec 16
  outageStatus : BitVec 16
  reserved200 : Alpha 200
  deriving DecidableEq, Repr

namespace ContingencyBroadcastMessage

def encode (message : ContingencyBroadcastMessage) : List UInt8 :=
  encodeUInt 2 message.streamNumber
    ++ (encodeUInt 2 message.outageStatus
    ++ (Alpha.encode message.reserved200))

def decode (bytes : List UInt8) : Option (ContingencyBroadcastMessage × List UInt8) := do
  let (streamNumber, bytes) ← decodeUInt 2 bytes
  let (outageStatus, bytes) ← decodeUInt 2 bytes
  let (reserved200, bytes) ← Alpha.decode 200 bytes
  pure ({ streamNumber, outageStatus, reserved200 }, bytes)

@[simp] theorem encode_length (message : ContingencyBroadcastMessage) : (encode message).length = 204 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : ContingencyBroadcastMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ContingencyBroadcastMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : ContingencyBroadcastMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end ContingencyBroadcastMessage

/-- Collateral User Status Change Response Message: 6 bytes -/
structure CollateralUserStatusChangeResponseMessage where
  userId : BitVec 32
  colUserBit : Alpha 1
  reserved1 : Alpha 1
  deriving DecidableEq, Repr

namespace CollateralUserStatusChangeResponseMessage

def encode (message : CollateralUserStatusChangeResponseMessage) : List UInt8 :=
  encodeUInt 4 message.userId
    ++ (Alpha.encode message.colUserBit
    ++ (Alpha.encode message.reserved1))

def decode (bytes : List UInt8) : Option (CollateralUserStatusChangeResponseMessage × List UInt8) := do
  let (userId, bytes) ← decodeUInt 4 bytes
  let (colUserBit, bytes) ← Alpha.decode 1 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  pure ({ userId, colUserBit, reserved1 }, bytes)

@[simp] theorem encode_length (message : CollateralUserStatusChangeResponseMessage) : (encode message).length = 6 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : CollateralUserStatusChangeResponseMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : CollateralUserStatusChangeResponseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : CollateralUserStatusChangeResponseMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end CollateralUserStatusChangeResponseMessage

/-- User Trade Modify Cancel Status Change Response Message: 6 bytes -/
structure UserTradeModifyCancelStatusChangeResponseMessage where
  userId : BitVec 32
  trdModCxlBit : Alpha 1
  reserved1 : Alpha 1
  deriving DecidableEq, Repr

namespace UserTradeModifyCancelStatusChangeResponseMessage

def encode (message : UserTradeModifyCancelStatusChangeResponseMessage) : List UInt8 :=
  encodeUInt 4 message.userId
    ++ (Alpha.encode message.trdModCxlBit
    ++ (Alpha.encode message.reserved1))

def decode (bytes : List UInt8) : Option (UserTradeModifyCancelStatusChangeResponseMessage × List UInt8) := do
  let (userId, bytes) ← decodeUInt 4 bytes
  let (trdModCxlBit, bytes) ← Alpha.decode 1 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  pure ({ userId, trdModCxlBit, reserved1 }, bytes)

@[simp] theorem encode_length (message : UserTradeModifyCancelStatusChangeResponseMessage) : (encode message).length = 6 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : UserTradeModifyCancelStatusChangeResponseMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : UserTradeModifyCancelStatusChangeResponseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : UserTradeModifyCancelStatusChangeResponseMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end UserTradeModifyCancelStatusChangeResponseMessage

/-- User Address Unlock Confirm Message: 40 bytes -/
structure UserAddressUnlockConfirmMessage where
  userId : BitVec 32
  reserved36 : Alpha 36
  deriving DecidableEq, Repr

namespace UserAddressUnlockConfirmMessage

def encode (message : UserAddressUnlockConfirmMessage) : List UInt8 :=
  encodeUInt 4 message.userId
    ++ (Alpha.encode message.reserved36)

def decode (bytes : List UInt8) : Option (UserAddressUnlockConfirmMessage × List UInt8) := do
  let (userId, bytes) ← decodeUInt 4 bytes
  let (reserved36, bytes) ← Alpha.decode 36 bytes
  pure ({ userId, reserved36 }, bytes)

@[simp] theorem encode_length (message : UserAddressUnlockConfirmMessage) : (encode message).length = 40 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : UserAddressUnlockConfirmMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : UserAddressUnlockConfirmMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : UserAddressUnlockConfirmMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end UserAddressUnlockConfirmMessage

/-- User Address Unlock Approve Message: 40 bytes -/
structure UserAddressUnlockApproveMessage where
  userId : BitVec 32
  reserved36 : Alpha 36
  deriving DecidableEq, Repr

namespace UserAddressUnlockApproveMessage

def encode (message : UserAddressUnlockApproveMessage) : List UInt8 :=
  encodeUInt 4 message.userId
    ++ (Alpha.encode message.reserved36)

def decode (bytes : List UInt8) : Option (UserAddressUnlockApproveMessage × List UInt8) := do
  let (userId, bytes) ← decodeUInt 4 bytes
  let (reserved36, bytes) ← Alpha.decode 36 bytes
  pure ({ userId, reserved36 }, bytes)

@[simp] theorem encode_length (message : UserAddressUnlockApproveMessage) : (encode message).length = 40 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : UserAddressUnlockApproveMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : UserAddressUnlockApproveMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : UserAddressUnlockApproveMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end UserAddressUnlockApproveMessage

/-- Giveup: 79 bytes -/
structure Giveup where
  orderNumber : Alpha 8
  fillNumber : BitVec 32
  instrumentName : Alpha 6
  symbol : Alpha 10
  expiryDate : BitVec 32
  strikePrice : BitVec 32
  optionType : Alpha 2
  caLevel : BitVec 16
  fillVolume : BitVec 32
  fillPrice : BitVec 32
  brokerId : Alpha 5
  filler : Alpha 1
  buySell : BitVec 16
  bookType : BitVec 16
  lastModifiedDateTime : BitVec 32
  initiatedByControl : Alpha 1
  openClose : Alpha 1
  reserved1 : Alpha 1
  participant : Alpha 12
  giveupFlag : Alpha 1
  deleted : Alpha 1
  deriving DecidableEq, Repr

namespace Giveup

def encode (message : Giveup) : List UInt8 :=
  Alpha.encode message.orderNumber
    ++ (encodeUInt 4 message.fillNumber
    ++ (Alpha.encode message.instrumentName
    ++ (Alpha.encode message.symbol
    ++ (encodeUInt 4 message.expiryDate
    ++ (encodeUInt 4 message.strikePrice
    ++ (Alpha.encode message.optionType
    ++ (encodeUInt 2 message.caLevel
    ++ (encodeUInt 4 message.fillVolume
    ++ (encodeUInt 4 message.fillPrice
    ++ (Alpha.encode message.brokerId
    ++ (Alpha.encode message.filler
    ++ (encodeUInt 2 message.buySell
    ++ (encodeUInt 2 message.bookType
    ++ (encodeUInt 4 message.lastModifiedDateTime
    ++ (Alpha.encode message.initiatedByControl
    ++ (Alpha.encode message.openClose
    ++ (Alpha.encode message.reserved1
    ++ (Alpha.encode message.participant
    ++ (Alpha.encode message.giveupFlag
    ++ (Alpha.encode message.deleted))))))))))))))))))))

def decode (bytes : List UInt8) : Option (Giveup × List UInt8) := do
  let (orderNumber, bytes) ← Alpha.decode 8 bytes
  let (fillNumber, bytes) ← decodeUInt 4 bytes
  let (instrumentName, bytes) ← Alpha.decode 6 bytes
  let (symbol, bytes) ← Alpha.decode 10 bytes
  let (expiryDate, bytes) ← decodeUInt 4 bytes
  let (strikePrice, bytes) ← decodeUInt 4 bytes
  let (optionType, bytes) ← Alpha.decode 2 bytes
  let (caLevel, bytes) ← decodeUInt 2 bytes
  let (fillVolume, bytes) ← decodeUInt 4 bytes
  let (fillPrice, bytes) ← decodeUInt 4 bytes
  let (brokerId, bytes) ← Alpha.decode 5 bytes
  let (filler, bytes) ← Alpha.decode 1 bytes
  let (buySell, bytes) ← decodeUInt 2 bytes
  let (bookType, bytes) ← decodeUInt 2 bytes
  let (lastModifiedDateTime, bytes) ← decodeUInt 4 bytes
  let (initiatedByControl, bytes) ← Alpha.decode 1 bytes
  let (openClose, bytes) ← Alpha.decode 1 bytes
  let (reserved1, bytes) ← Alpha.decode 1 bytes
  let (participant, bytes) ← Alpha.decode 12 bytes
  let (giveupFlag, bytes) ← Alpha.decode 1 bytes
  let (deleted, bytes) ← Alpha.decode 1 bytes
  pure ({ orderNumber, fillNumber, instrumentName, symbol, expiryDate, strikePrice, optionType, caLevel, fillVolume, fillPrice, brokerId, filler, buySell, bookType, lastModifiedDateTime, initiatedByControl, openClose, reserved1, participant, giveupFlag, deleted }, bytes)

@[simp] theorem encode_length (message : Giveup) : (encode message).length = 79 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : Giveup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Giveup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end Giveup

/-- Giveup Confirmation Message: 81 bytes -/
structure GiveupConfirmationMessage where
  reasonCode : BitVec 16
  giveup : Giveup
  deriving DecidableEq, Repr

namespace GiveupConfirmationMessage

def encode (message : GiveupConfirmationMessage) : List UInt8 :=
  encodeUInt 2 message.reasonCode
    ++ (Giveup.encode message.giveup)

def decode (bytes : List UInt8) : Option (GiveupConfirmationMessage × List UInt8) := do
  let (reasonCode, bytes) ← decodeUInt 2 bytes
  let (giveup, bytes) ← Giveup.decode bytes
  pure ({ reasonCode, giveup }, bytes)

@[simp] theorem encode_length (message : GiveupConfirmationMessage) : (encode message).length = 81 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Giveup.encode_length]

theorem encode_length_pos (message : GiveupConfirmationMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : GiveupConfirmationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Giveup.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : GiveupConfirmationMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end GiveupConfirmationMessage

/-- Order Cancellation Confirmation Message -/
structure OrderCancellationConfirmationMessage where
  cancellationConfirmationBody : OrderEntryBody ⊕ (SpreadOrderBody)
  deriving DecidableEq, Repr

namespace OrderCancellationConfirmationMessage

def encode (message : OrderCancellationConfirmationMessage) : List UInt8 :=
  encodeEither OrderEntryBody.encode (SpreadOrderBody.encode) message.cancellationConfirmationBody

def decode (bytes : List UInt8) : Option OrderCancellationConfirmationMessage := do
  let cancellationConfirmationBody ← decodeByWidth 276 (decodeWhole OrderEntryBody.decode) ((decodeWhole SpreadOrderBody.decode)) bytes
  pure { cancellationConfirmationBody }

theorem decode_encode (message : OrderCancellationConfirmationMessage) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeByWidth_encodeEither OrderEntryBody.encode (decodeWhole OrderEntryBody.decode) (SpreadOrderBody.encode) ((decodeWhole SpreadOrderBody.decode)) 276 OrderEntryBody.encode_length (by intro item; simp [SpreadOrderBody.encode_length]) (decodeWhole_encode OrderEntryBody.encode OrderEntryBody.decode OrderEntryBody.decode_encode) ((decodeWhole_encode SpreadOrderBody.encode SpreadOrderBody.decode SpreadOrderBody.decode_encode)), some_bind]
  rfl

end OrderCancellationConfirmationMessage

/-- Portfolio Data: 19 bytes -/
structure PortfolioData where
  portfolio : Alpha 10
  token : BitVec 32
  lastUpdateDtTime : BitVec 32
  deleteFlag : DeleteFlag
  deriving DecidableEq, Repr

namespace PortfolioData

def encode (message : PortfolioData) : List UInt8 :=
  Alpha.encode message.portfolio
    ++ (encodeUInt 4 message.token
    ++ (encodeUInt 4 message.lastUpdateDtTime
    ++ (DeleteFlag.encode message.deleteFlag)))

def decode (bytes : List UInt8) : Option (PortfolioData × List UInt8) := do
  let (portfolio, bytes) ← Alpha.decode 10 bytes
  let (token, bytes) ← decodeUInt 4 bytes
  let (lastUpdateDtTime, bytes) ← decodeUInt 4 bytes
  let (deleteFlag, bytes) ← DeleteFlag.decode bytes
  pure ({ portfolio, token, lastUpdateDtTime, deleteFlag }, bytes)

@[simp] theorem encode_length (message : PortfolioData) : (encode message).length = 19 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length, DeleteFlag.encode_length]

theorem encode_length_pos (message : PortfolioData) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : PortfolioData) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [DeleteFlag.decode_encode, some_bind]
  rfl

end PortfolioData

/-- Exchange Portfolio Response Message: 289 bytes -/
structure ExchangePortfolioResponseMessage where
  noOfRecords : BitVec 16
  moreRecords : Alpha 1
  filler : Alpha 1
  portfolioData : Exact 15 PortfolioData
  deriving DecidableEq, Repr

namespace ExchangePortfolioResponseMessage

def encode (message : ExchangePortfolioResponseMessage) : List UInt8 :=
  encodeUInt 2 message.noOfRecords
    ++ (Alpha.encode message.moreRecords
    ++ (Alpha.encode message.filler
    ++ (encodeMany PortfolioData.encode message.portfolioData.val)))

def decode (bytes : List UInt8) : Option (ExchangePortfolioResponseMessage × List UInt8) := do
  let (noOfRecords, bytes) ← decodeUInt 2 bytes
  let (moreRecords, bytes) ← Alpha.decode 1 bytes
  let (filler, bytes) ← Alpha.decode 1 bytes
  let (portfolioData_, bytes) ← decodeMany PortfolioData.decode 15 bytes
  if fits_portfolioData : portfolioData_.length = 15 then
    pure ({ noOfRecords, moreRecords, filler, portfolioData := ⟨portfolioData_, fits_portfolioData⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : ExchangePortfolioResponseMessage) : (encode message).length = 289 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length, encodeMany_length_const PortfolioData.encode 19 PortfolioData.encode_length, message.portfolioData.length_eq]

theorem encode_length_pos (message : ExchangePortfolioResponseMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ExchangePortfolioResponseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeMany_exact 15 PortfolioData.encode PortfolioData.decode PortfolioData.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.portfolioData.length_eq]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : ExchangePortfolioResponseMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end ExchangePortfolioResponseMessage

/-- Error Response Message: 142 bytes -/
structure ErrorResponseMessage where
  key : Alpha 14
  errorMessage : Alpha 128
  deriving DecidableEq, Repr

namespace ErrorResponseMessage

def encode (message : ErrorResponseMessage) : List UInt8 :=
  Alpha.encode message.key
    ++ (Alpha.encode message.errorMessage)

def decode (bytes : List UInt8) : Option (ErrorResponseMessage × List UInt8) := do
  let (key, bytes) ← Alpha.decode 14 bytes
  let (errorMessage, bytes) ← Alpha.decode 128 bytes
  pure ({ key, errorMessage }, bytes)

@[simp] theorem encode_length (message : ErrorResponseMessage) : (encode message).length = 142 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length]

theorem encode_length_pos (message : ErrorResponseMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ErrorResponseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : ErrorResponseMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end ErrorResponseMessage

/-- Branch Limits: 32 bytes -/
structure BranchLimits where
  branchBuyValueLimit : Alpha 8
  branchSellValueLimit : Alpha 8
  reserved16 : Alpha 16
  deriving DecidableEq, Repr

namespace BranchLimits

def encode (message : BranchLimits) : List UInt8 :=
  Alpha.encode message.branchBuyValueLimit
    ++ (Alpha.encode message.branchSellValueLimit
    ++ (Alpha.encode message.reserved16))

def decode (bytes : List UInt8) : Option (BranchLimits × List UInt8) := do
  let (branchBuyValueLimit, bytes) ← Alpha.decode 8 bytes
  let (branchSellValueLimit, bytes) ← Alpha.decode 8 bytes
  let (reserved16, bytes) ← Alpha.decode 16 bytes
  pure ({ branchBuyValueLimit, branchSellValueLimit, reserved16 }, bytes)

@[simp] theorem encode_length (message : BranchLimits) : (encode message).length = 32 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length]

theorem encode_length_pos (message : BranchLimits) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : BranchLimits) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end BranchLimits

/-- Branch Order Value Limit Update Response Message: 96 bytes -/
structure BranchOrderValueLimitUpdateResponseMessage where
  brokerId : Alpha 5
  reserved25 : Alpha 25
  branchId : BitVec 16
  branchLimits : Exact 2 BranchLimits
  deriving DecidableEq, Repr

namespace BranchOrderValueLimitUpdateResponseMessage

def encode (message : BranchOrderValueLimitUpdateResponseMessage) : List UInt8 :=
  Alpha.encode message.brokerId
    ++ (Alpha.encode message.reserved25
    ++ (encodeUInt 2 message.branchId
    ++ (encodeMany BranchLimits.encode message.branchLimits.val)))

def decode (bytes : List UInt8) : Option (BranchOrderValueLimitUpdateResponseMessage × List UInt8) := do
  let (brokerId, bytes) ← Alpha.decode 5 bytes
  let (reserved25, bytes) ← Alpha.decode 25 bytes
  let (branchId, bytes) ← decodeUInt 2 bytes
  let (branchLimits_, bytes) ← decodeMany BranchLimits.decode 2 bytes
  if fits_branchLimits : branchLimits_.length = 2 then
    pure ({ brokerId, reserved25, branchId, branchLimits := ⟨branchLimits_, fits_branchLimits⟩ }, bytes)
  else none

@[simp] theorem encode_length (message : BranchOrderValueLimitUpdateResponseMessage) : (encode message).length = 96 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length, encodeMany_length_const BranchLimits.encode 32 BranchLimits.encode_length, message.branchLimits.length_eq]

theorem encode_length_pos (message : BranchOrderValueLimitUpdateResponseMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : BranchOrderValueLimitUpdateResponseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_exact 2 BranchLimits.encode BranchLimits.decode BranchLimits.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.branchLimits.length_eq]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : BranchOrderValueLimitUpdateResponseMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end BranchOrderValueLimitUpdateResponseMessage

/-- Reset User Password Response Message: 18 bytes -/
structure ResetUserPasswordResponseMessage where
  userId : BitVec 32
  reserved14 : Alpha 14
  deriving DecidableEq, Repr

namespace ResetUserPasswordResponseMessage

def encode (message : ResetUserPasswordResponseMessage) : List UInt8 :=
  encodeUInt 4 message.userId
    ++ (Alpha.encode message.reserved14)

def decode (bytes : List UInt8) : Option (ResetUserPasswordResponseMessage × List UInt8) := do
  let (userId, bytes) ← decodeUInt 4 bytes
  let (reserved14, bytes) ← Alpha.decode 14 bytes
  pure ({ userId, reserved14 }, bytes)

@[simp] theorem encode_length (message : ResetUserPasswordResponseMessage) : (encode message).length = 18 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : ResetUserPasswordResponseMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ResetUserPasswordResponseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : ResetUserPasswordResponseMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end ResetUserPasswordResponseMessage

/-- Invalid Message Length Response Message -/
structure InvalidMessageLengthResponseMessage where
  returnedRequestPayload : Capped 65495
  deriving DecidableEq, Repr

namespace InvalidMessageLengthResponseMessage

def encode (message : InvalidMessageLengthResponseMessage) : List UInt8 :=
  message.returnedRequestPayload.val

def decode (bytes : List UInt8) : Option InvalidMessageLengthResponseMessage := do
  let returnedRequestPayload_ := bytes
  if fits_returnedRequestPayload : returnedRequestPayload_.length ≤ 65495 then
    pure { returnedRequestPayload := ⟨returnedRequestPayload_, fits_returnedRequestPayload⟩ }
  else none

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : InvalidMessageLengthResponseMessage) : (encode message).length ≤ 65495 := by
  have bound_returnedRequestPayload := message.returnedRequestPayload.length_le
  unfold encode
  omega

theorem decode_encode (message : InvalidMessageLengthResponseMessage) : decode (encode message) = some message := by
  unfold decode encode
  rw [dite_eq_left message.returnedRequestPayload.length_le]
  rfl

end InvalidMessageLengthResponseMessage

/-- Trade Inquiry Message: 194 bytes -/
structure TradeInquiryMessage where
  tokenNo : BitVec 32
  contractDesc : ContractDesc
  fillNumber : BitVec 32
  fillQuantity : BitVec 32
  fillPrice : BitVec 32
  mktType : MktType
  buyOpenClose : Alpha 1
  reserved4 : Alpha 4
  buyBrokerId : Alpha 5
  sellBrokerId : Alpha 5
  traderId : BitVec 32
  requestedBy : Alpha 1
  sellOpenClose : Alpha 1
  buyAccountNumber : Alpha 10
  sellAccountNumber : Alpha 10
  reserved24 : Alpha 24
  reserved2 : Alpha 2
  secondReserved2 : Alpha 2
  buyPan : Alpha 10
  sellPan : Alpha 10
  reserved60 : Alpha 60
  deriving DecidableEq, Repr

namespace TradeInquiryMessage

def encode (message : TradeInquiryMessage) : List UInt8 :=
  encodeUInt 4 message.tokenNo
    ++ (ContractDesc.encode message.contractDesc
    ++ (encodeUInt 4 message.fillNumber
    ++ (encodeUInt 4 message.fillQuantity
    ++ (encodeUInt 4 message.fillPrice
    ++ (MktType.encode message.mktType
    ++ (Alpha.encode message.buyOpenClose
    ++ (Alpha.encode message.reserved4
    ++ (Alpha.encode message.buyBrokerId
    ++ (Alpha.encode message.sellBrokerId
    ++ (encodeUInt 4 message.traderId
    ++ (Alpha.encode message.requestedBy
    ++ (Alpha.encode message.sellOpenClose
    ++ (Alpha.encode message.buyAccountNumber
    ++ (Alpha.encode message.sellAccountNumber
    ++ (Alpha.encode message.reserved24
    ++ (Alpha.encode message.reserved2
    ++ (Alpha.encode message.secondReserved2
    ++ (Alpha.encode message.buyPan
    ++ (Alpha.encode message.sellPan
    ++ (Alpha.encode message.reserved60))))))))))))))))))))

def decode (bytes : List UInt8) : Option (TradeInquiryMessage × List UInt8) := do
  let (tokenNo, bytes) ← decodeUInt 4 bytes
  let (contractDesc, bytes) ← ContractDesc.decode bytes
  let (fillNumber, bytes) ← decodeUInt 4 bytes
  let (fillQuantity, bytes) ← decodeUInt 4 bytes
  let (fillPrice, bytes) ← decodeUInt 4 bytes
  let (mktType, bytes) ← MktType.decode bytes
  let (buyOpenClose, bytes) ← Alpha.decode 1 bytes
  let (reserved4, bytes) ← Alpha.decode 4 bytes
  let (buyBrokerId, bytes) ← Alpha.decode 5 bytes
  let (sellBrokerId, bytes) ← Alpha.decode 5 bytes
  let (traderId, bytes) ← decodeUInt 4 bytes
  let (requestedBy, bytes) ← Alpha.decode 1 bytes
  let (sellOpenClose, bytes) ← Alpha.decode 1 bytes
  let (buyAccountNumber, bytes) ← Alpha.decode 10 bytes
  let (sellAccountNumber, bytes) ← Alpha.decode 10 bytes
  let (reserved24, bytes) ← Alpha.decode 24 bytes
  let (reserved2, bytes) ← Alpha.decode 2 bytes
  let (secondReserved2, bytes) ← Alpha.decode 2 bytes
  let (buyPan, bytes) ← Alpha.decode 10 bytes
  let (sellPan, bytes) ← Alpha.decode 10 bytes
  let (reserved60, bytes) ← Alpha.decode 60 bytes
  pure ({ tokenNo, contractDesc, fillNumber, fillQuantity, fillPrice, mktType, buyOpenClose, reserved4, buyBrokerId, sellBrokerId, traderId, requestedBy, sellOpenClose, buyAccountNumber, sellAccountNumber, reserved24, reserved2, secondReserved2, buyPan, sellPan, reserved60 }, bytes)

@[simp] theorem encode_length (message : TradeInquiryMessage) : (encode message).length = 194 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, ContractDesc.encode_length, MktType.encode_length, Alpha.encode_length]

theorem encode_length_pos (message : TradeInquiryMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TradeInquiryMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, ContractDesc.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, MktType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

/-- Decoded as the whole of a frame: nothing follows -/
theorem decode_encode_nil (message : TradeInquiryMessage) : decode (encode message) = some (message, []) :=
  List.append_nil (encode message) ▸ decode_encode message []

end TradeInquiryMessage

/-- Any Server Message Payload, selected by Transaction Code -/
inductive ServerMessagePayload where
  | signOnRequestOutMessage (message : SignOnRequestOutMessage) -- 2301
  | signOnRequestOutMessage5585 (message : SignOnRequestOutMessage) -- 5585
  | signOffRequestOutMessage (message : SignOffRequestOutMessage) -- 2321
  | systemInformationOutMessage (message : SystemInformationOutMessage) -- 1601
  | systemInformationOutMessage7321 (message : SystemInformationOutMessage) -- 7321
  | gatewayRouterResponseMessage (message : GatewayRouterResponseMessage) -- 2401
  | updateLocalDatabaseHeaderMessage (message : UpdateLocalDatabaseHeaderMessage) -- 7307
  | updateLocalDatabaseTrailerMessage (message : UpdateLocalDatabaseTrailerMessage) -- 7308
  | updateLocalDatabaseDataMessage (message : UpdateLocalDatabaseDataMessage) -- 7304
  | headerRecordMessage (message : HeaderRecordMessage) -- 7011
  | messageRecordMessage (message : MessageRecordMessage) -- 7021
  | trailerRecordMessage (message : TrailerRecordMessage) -- 7031
  | orderConfirmationMessage (message : OrderConfirmationMessage) -- 2073
  | orderModificationConfirmationMessage (message : OrderModificationConfirmationMessage) -- 2074
  | orderResponseMessage (message : OrderResponseMessage) -- 2012
  | orderResponseMessage2042 (message : OrderResponseMessage) -- 2042
  | orderResponseMessage2072 (message : OrderResponseMessage) -- 2072
  | orderResponseMessage2170 (message : OrderResponseMessage) -- 2170
  | orderResponseMessage2231 (message : OrderResponseMessage) -- 2231
  | orderResponseMessage9002 (message : OrderResponseMessage) -- 9002
  | orderResponseMessage2008 (message : OrderResponseMessage) -- 2008
  | orderResponseMessage2009 (message : OrderResponseMessage) -- 2009
  | orderResponseMessage2076 (message : OrderResponseMessage) -- 2076
  | spreadOrderResponseMessage (message : SpreadOrderResponseMessage) -- 2124
  | spreadOrderResponseMessage2125 (message : SpreadOrderResponseMessage) -- 2125
  | spreadOrderResponseMessage2126 (message : SpreadOrderResponseMessage) -- 2126
  | spreadOrderResponseMessage2127 (message : SpreadOrderResponseMessage) -- 2127
  | spreadOrderResponseMessage2130 (message : SpreadOrderResponseMessage) -- 2130
  | spreadOrderResponseMessage2131 (message : SpreadOrderResponseMessage) -- 2131
  | spreadOrderResponseMessage2132 (message : SpreadOrderResponseMessage) -- 2132
  | spreadOrderResponseMessage2133 (message : SpreadOrderResponseMessage) -- 2133
  | spreadOrderResponseMessage2136 (message : SpreadOrderResponseMessage) -- 2136
  | spreadOrderResponseMessage2154 (message : SpreadOrderResponseMessage) -- 2154
  | spreadOrderResponseMessage2155 (message : SpreadOrderResponseMessage) -- 2155
  | spreadOrderResponseMessage2156 (message : SpreadOrderResponseMessage) -- 2156
  | spreadOrderResponseMessage9004 (message : SpreadOrderResponseMessage) -- 9004
  | tradeConfirmationMessage (message : TradeConfirmationMessage) -- 2222
  | tradeConfirmationMessage2212 (message : TradeConfirmationMessage) -- 2212
  | tradeConfirmationMessage2282 (message : TradeConfirmationMessage) -- 2282
  | tradeConfirmationMessage2286 (message : TradeConfirmationMessage) -- 2286
  | tradeConfirmationMessage2287 (message : TradeConfirmationMessage) -- 2287
  | tradeConfirmationMessage2288 (message : TradeConfirmationMessage) -- 2288
  | userOrderLimitUpdateMessage (message : UserOrderLimitUpdateMessage) -- 5731
  | dealerLimitUpdateMessage (message : DealerLimitUpdateMessage) -- 5733
  | spreadOrderLimitUpdateMessage (message : SpreadOrderLimitUpdateMessage) -- 5772
  | controlMessageToTraderMessage (message : ControlMessageToTraderMessage) -- 5295
  | marketStatisticsReportMessage (message : MarketStatisticsReportMessage) -- 1833
  | enhancedMarketStatisticsReportMessage (message : EnhancedMarketStatisticsReportMessage) -- 11833
  | marketIndexReportMessage (message : MarketIndexReportMessage) -- 1836
  | industryIndexReportMessage (message : IndustryIndexReportMessage) -- 1837
  | sectorIndexReportMessage (message : SectorIndexReportMessage) -- 1838
  | spreadBhavcopyMessage (message : SpreadBhavcopyMessage) -- 1862
  | globalIndicesMessage (message : GlobalIndicesMessage) -- 7732
  | globalContractsMessage (message : GlobalContractsMessage) -- 7733
  | secureBoxRegistrationResponseOutMessage (message : SecureBoxRegistrationResponseOutMessage) -- 23009
  | boxSignOnRequestOutMessage (message : BoxSignOnRequestOutMessage) -- 23001
  | contingencyBroadcastMessage (message : ContingencyBroadcastMessage) -- 5294
  | collateralUserStatusChangeResponseMessage (message : CollateralUserStatusChangeResponseMessage) -- 5745
  | userTradeModifyCancelStatusChangeResponseMessage (message : UserTradeModifyCancelStatusChangeResponseMessage) -- 5739
  | userAddressUnlockConfirmMessage (message : UserAddressUnlockConfirmMessage) -- 5428
  | userAddressUnlockApproveMessage (message : UserAddressUnlockApproveMessage) -- 5483
  | userAddressUnlockApproveMessage5484 (message : UserAddressUnlockApproveMessage) -- 5484
  | giveupConfirmationMessage (message : GiveupConfirmationMessage) -- 4506
  | giveupConfirmationMessage4507 (message : GiveupConfirmationMessage) -- 4507
  | orderCancellationConfirmationMessage (message : OrderCancellationConfirmationMessage) -- 2075
  | exchangePortfolioResponseMessage (message : ExchangePortfolioResponseMessage) -- 1776
  | errorResponseMessage (message : ErrorResponseMessage) -- 2302
  | branchOrderValueLimitUpdateResponseMessage (message : BranchOrderValueLimitUpdateResponseMessage) -- 5717
  | resetUserPasswordResponseMessage (message : ResetUserPasswordResponseMessage) -- 5741
  | invalidMessageLengthResponseMessage (message : InvalidMessageLengthResponseMessage) -- 2322
  | tradeInquiryMessage (message : TradeInquiryMessage) -- 5441
  | tradeInquiryMessage2223 (message : TradeInquiryMessage) -- 2223
  deriving DecidableEq, Repr

namespace ServerMessagePayload

/-- The Transaction Code each message is sent under -/
def tag : ServerMessagePayload → BitVec 16
  | .signOnRequestOutMessage _ => 2301
  | .signOnRequestOutMessage5585 _ => 5585
  | .signOffRequestOutMessage _ => 2321
  | .systemInformationOutMessage _ => 1601
  | .systemInformationOutMessage7321 _ => 7321
  | .gatewayRouterResponseMessage _ => 2401
  | .updateLocalDatabaseHeaderMessage _ => 7307
  | .updateLocalDatabaseTrailerMessage _ => 7308
  | .updateLocalDatabaseDataMessage _ => 7304
  | .headerRecordMessage _ => 7011
  | .messageRecordMessage _ => 7021
  | .trailerRecordMessage _ => 7031
  | .orderConfirmationMessage _ => 2073
  | .orderModificationConfirmationMessage _ => 2074
  | .orderResponseMessage _ => 2012
  | .orderResponseMessage2042 _ => 2042
  | .orderResponseMessage2072 _ => 2072
  | .orderResponseMessage2170 _ => 2170
  | .orderResponseMessage2231 _ => 2231
  | .orderResponseMessage9002 _ => 9002
  | .orderResponseMessage2008 _ => 2008
  | .orderResponseMessage2009 _ => 2009
  | .orderResponseMessage2076 _ => 2076
  | .spreadOrderResponseMessage _ => 2124
  | .spreadOrderResponseMessage2125 _ => 2125
  | .spreadOrderResponseMessage2126 _ => 2126
  | .spreadOrderResponseMessage2127 _ => 2127
  | .spreadOrderResponseMessage2130 _ => 2130
  | .spreadOrderResponseMessage2131 _ => 2131
  | .spreadOrderResponseMessage2132 _ => 2132
  | .spreadOrderResponseMessage2133 _ => 2133
  | .spreadOrderResponseMessage2136 _ => 2136
  | .spreadOrderResponseMessage2154 _ => 2154
  | .spreadOrderResponseMessage2155 _ => 2155
  | .spreadOrderResponseMessage2156 _ => 2156
  | .spreadOrderResponseMessage9004 _ => 9004
  | .tradeConfirmationMessage _ => 2222
  | .tradeConfirmationMessage2212 _ => 2212
  | .tradeConfirmationMessage2282 _ => 2282
  | .tradeConfirmationMessage2286 _ => 2286
  | .tradeConfirmationMessage2287 _ => 2287
  | .tradeConfirmationMessage2288 _ => 2288
  | .userOrderLimitUpdateMessage _ => 5731
  | .dealerLimitUpdateMessage _ => 5733
  | .spreadOrderLimitUpdateMessage _ => 5772
  | .controlMessageToTraderMessage _ => 5295
  | .marketStatisticsReportMessage _ => 1833
  | .enhancedMarketStatisticsReportMessage _ => 11833
  | .marketIndexReportMessage _ => 1836
  | .industryIndexReportMessage _ => 1837
  | .sectorIndexReportMessage _ => 1838
  | .spreadBhavcopyMessage _ => 1862
  | .globalIndicesMessage _ => 7732
  | .globalContractsMessage _ => 7733
  | .secureBoxRegistrationResponseOutMessage _ => 23009
  | .boxSignOnRequestOutMessage _ => 23001
  | .contingencyBroadcastMessage _ => 5294
  | .collateralUserStatusChangeResponseMessage _ => 5745
  | .userTradeModifyCancelStatusChangeResponseMessage _ => 5739
  | .userAddressUnlockConfirmMessage _ => 5428
  | .userAddressUnlockApproveMessage _ => 5483
  | .userAddressUnlockApproveMessage5484 _ => 5484
  | .giveupConfirmationMessage _ => 4506
  | .giveupConfirmationMessage4507 _ => 4507
  | .orderCancellationConfirmationMessage _ => 2075
  | .exchangePortfolioResponseMessage _ => 1776
  | .errorResponseMessage _ => 2302
  | .branchOrderValueLimitUpdateResponseMessage _ => 5717
  | .resetUserPasswordResponseMessage _ => 5741
  | .invalidMessageLengthResponseMessage _ => 2322
  | .tradeInquiryMessage _ => 5441
  | .tradeInquiryMessage2223 _ => 2223

def encode : ServerMessagePayload → List UInt8
  | .signOnRequestOutMessage message => SignOnRequestOutMessage.encode message
  | .signOnRequestOutMessage5585 message => SignOnRequestOutMessage.encode message
  | .signOffRequestOutMessage message => SignOffRequestOutMessage.encode message
  | .systemInformationOutMessage message => SystemInformationOutMessage.encode message
  | .systemInformationOutMessage7321 message => SystemInformationOutMessage.encode message
  | .gatewayRouterResponseMessage message => GatewayRouterResponseMessage.encode message
  | .updateLocalDatabaseHeaderMessage message => UpdateLocalDatabaseHeaderMessage.encode message
  | .updateLocalDatabaseTrailerMessage message => UpdateLocalDatabaseTrailerMessage.encode message
  | .updateLocalDatabaseDataMessage message => UpdateLocalDatabaseDataMessage.encode message
  | .headerRecordMessage message => HeaderRecordMessage.encode message
  | .messageRecordMessage message => MessageRecordMessage.encode message
  | .trailerRecordMessage message => TrailerRecordMessage.encode message
  | .orderConfirmationMessage message => OrderConfirmationMessage.encode message
  | .orderModificationConfirmationMessage message => OrderModificationConfirmationMessage.encode message
  | .orderResponseMessage message => OrderResponseMessage.encode message
  | .orderResponseMessage2042 message => OrderResponseMessage.encode message
  | .orderResponseMessage2072 message => OrderResponseMessage.encode message
  | .orderResponseMessage2170 message => OrderResponseMessage.encode message
  | .orderResponseMessage2231 message => OrderResponseMessage.encode message
  | .orderResponseMessage9002 message => OrderResponseMessage.encode message
  | .orderResponseMessage2008 message => OrderResponseMessage.encode message
  | .orderResponseMessage2009 message => OrderResponseMessage.encode message
  | .orderResponseMessage2076 message => OrderResponseMessage.encode message
  | .spreadOrderResponseMessage message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2125 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2126 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2127 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2130 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2131 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2132 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2133 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2136 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2154 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2155 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage2156 message => SpreadOrderResponseMessage.encode message
  | .spreadOrderResponseMessage9004 message => SpreadOrderResponseMessage.encode message
  | .tradeConfirmationMessage message => TradeConfirmationMessage.encode message
  | .tradeConfirmationMessage2212 message => TradeConfirmationMessage.encode message
  | .tradeConfirmationMessage2282 message => TradeConfirmationMessage.encode message
  | .tradeConfirmationMessage2286 message => TradeConfirmationMessage.encode message
  | .tradeConfirmationMessage2287 message => TradeConfirmationMessage.encode message
  | .tradeConfirmationMessage2288 message => TradeConfirmationMessage.encode message
  | .userOrderLimitUpdateMessage message => UserOrderLimitUpdateMessage.encode message
  | .dealerLimitUpdateMessage message => DealerLimitUpdateMessage.encode message
  | .spreadOrderLimitUpdateMessage message => SpreadOrderLimitUpdateMessage.encode message
  | .controlMessageToTraderMessage message => ControlMessageToTraderMessage.encode message
  | .marketStatisticsReportMessage message => MarketStatisticsReportMessage.encode message
  | .enhancedMarketStatisticsReportMessage message => EnhancedMarketStatisticsReportMessage.encode message
  | .marketIndexReportMessage message => MarketIndexReportMessage.encode message
  | .industryIndexReportMessage message => IndustryIndexReportMessage.encode message
  | .sectorIndexReportMessage message => SectorIndexReportMessage.encode message
  | .spreadBhavcopyMessage message => SpreadBhavcopyMessage.encode message
  | .globalIndicesMessage message => GlobalIndicesMessage.encode message
  | .globalContractsMessage message => GlobalContractsMessage.encode message
  | .secureBoxRegistrationResponseOutMessage message => SecureBoxRegistrationResponseOutMessage.encode message
  | .boxSignOnRequestOutMessage message => BoxSignOnRequestOutMessage.encode message
  | .contingencyBroadcastMessage message => ContingencyBroadcastMessage.encode message
  | .collateralUserStatusChangeResponseMessage message => CollateralUserStatusChangeResponseMessage.encode message
  | .userTradeModifyCancelStatusChangeResponseMessage message => UserTradeModifyCancelStatusChangeResponseMessage.encode message
  | .userAddressUnlockConfirmMessage message => UserAddressUnlockConfirmMessage.encode message
  | .userAddressUnlockApproveMessage message => UserAddressUnlockApproveMessage.encode message
  | .userAddressUnlockApproveMessage5484 message => UserAddressUnlockApproveMessage.encode message
  | .giveupConfirmationMessage message => GiveupConfirmationMessage.encode message
  | .giveupConfirmationMessage4507 message => GiveupConfirmationMessage.encode message
  | .orderCancellationConfirmationMessage message => OrderCancellationConfirmationMessage.encode message
  | .exchangePortfolioResponseMessage message => ExchangePortfolioResponseMessage.encode message
  | .errorResponseMessage message => ErrorResponseMessage.encode message
  | .branchOrderValueLimitUpdateResponseMessage message => BranchOrderValueLimitUpdateResponseMessage.encode message
  | .resetUserPasswordResponseMessage message => ResetUserPasswordResponseMessage.encode message
  | .invalidMessageLengthResponseMessage message => InvalidMessageLengthResponseMessage.encode message
  | .tradeInquiryMessage message => TradeInquiryMessage.encode message
  | .tradeInquiryMessage2223 message => TradeInquiryMessage.encode message

/-- Decoded from the whole of the frame: a message that reads to its end takes it all, any other must leave nothing -/
def decode (tag : BitVec 16) (bytes : List UInt8) : Option ServerMessagePayload :=
  if tag = 2301 then (SignOnRequestOutMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.signOnRequestOutMessage message) else none
  else if tag = 5585 then (SignOnRequestOutMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.signOnRequestOutMessage5585 message) else none
  else if tag = 2321 then (SignOffRequestOutMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.signOffRequestOutMessage message) else none
  else if tag = 1601 then (SystemInformationOutMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.systemInformationOutMessage message) else none
  else if tag = 7321 then (SystemInformationOutMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.systemInformationOutMessage7321 message) else none
  else if tag = 2401 then (GatewayRouterResponseMessage.decode bytes).map fun message => .gatewayRouterResponseMessage message
  else if tag = 7307 then (UpdateLocalDatabaseHeaderMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.updateLocalDatabaseHeaderMessage message) else none
  else if tag = 7308 then (UpdateLocalDatabaseTrailerMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.updateLocalDatabaseTrailerMessage message) else none
  else if tag = 7304 then (UpdateLocalDatabaseDataMessage.decode bytes).map fun message => .updateLocalDatabaseDataMessage message
  else if tag = 7011 then (HeaderRecordMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.headerRecordMessage message) else none
  else if tag = 7021 then (MessageRecordMessage.decode bytes).map fun message => .messageRecordMessage message
  else if tag = 7031 then (TrailerRecordMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.trailerRecordMessage message) else none
  else if tag = 2073 then (OrderConfirmationMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderConfirmationMessage message) else none
  else if tag = 2074 then (OrderModificationConfirmationMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderModificationConfirmationMessage message) else none
  else if tag = 2012 then (OrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderResponseMessage message) else none
  else if tag = 2042 then (OrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderResponseMessage2042 message) else none
  else if tag = 2072 then (OrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderResponseMessage2072 message) else none
  else if tag = 2170 then (OrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderResponseMessage2170 message) else none
  else if tag = 2231 then (OrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderResponseMessage2231 message) else none
  else if tag = 9002 then (OrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderResponseMessage9002 message) else none
  else if tag = 2008 then (OrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderResponseMessage2008 message) else none
  else if tag = 2009 then (OrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderResponseMessage2009 message) else none
  else if tag = 2076 then (OrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.orderResponseMessage2076 message) else none
  else if tag = 2124 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage message) else none
  else if tag = 2125 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2125 message) else none
  else if tag = 2126 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2126 message) else none
  else if tag = 2127 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2127 message) else none
  else if tag = 2130 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2130 message) else none
  else if tag = 2131 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2131 message) else none
  else if tag = 2132 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2132 message) else none
  else if tag = 2133 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2133 message) else none
  else if tag = 2136 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2136 message) else none
  else if tag = 2154 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2154 message) else none
  else if tag = 2155 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2155 message) else none
  else if tag = 2156 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage2156 message) else none
  else if tag = 9004 then (SpreadOrderResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderResponseMessage9004 message) else none
  else if tag = 2222 then (TradeConfirmationMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.tradeConfirmationMessage message) else none
  else if tag = 2212 then (TradeConfirmationMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.tradeConfirmationMessage2212 message) else none
  else if tag = 2282 then (TradeConfirmationMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.tradeConfirmationMessage2282 message) else none
  else if tag = 2286 then (TradeConfirmationMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.tradeConfirmationMessage2286 message) else none
  else if tag = 2287 then (TradeConfirmationMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.tradeConfirmationMessage2287 message) else none
  else if tag = 2288 then (TradeConfirmationMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.tradeConfirmationMessage2288 message) else none
  else if tag = 5731 then (UserOrderLimitUpdateMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.userOrderLimitUpdateMessage message) else none
  else if tag = 5733 then (DealerLimitUpdateMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.dealerLimitUpdateMessage message) else none
  else if tag = 5772 then (SpreadOrderLimitUpdateMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadOrderLimitUpdateMessage message) else none
  else if tag = 5295 then (ControlMessageToTraderMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.controlMessageToTraderMessage message) else none
  else if tag = 1833 then (MarketStatisticsReportMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.marketStatisticsReportMessage message) else none
  else if tag = 11833 then (EnhancedMarketStatisticsReportMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.enhancedMarketStatisticsReportMessage message) else none
  else if tag = 1836 then (MarketIndexReportMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.marketIndexReportMessage message) else none
  else if tag = 1837 then (IndustryIndexReportMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.industryIndexReportMessage message) else none
  else if tag = 1838 then (SectorIndexReportMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.sectorIndexReportMessage message) else none
  else if tag = 1862 then (SpreadBhavcopyMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.spreadBhavcopyMessage message) else none
  else if tag = 7732 then (GlobalIndicesMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.globalIndicesMessage message) else none
  else if tag = 7733 then (GlobalContractsMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.globalContractsMessage message) else none
  else if tag = 23009 then (SecureBoxRegistrationResponseOutMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.secureBoxRegistrationResponseOutMessage message) else none
  else if tag = 23001 then (BoxSignOnRequestOutMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.boxSignOnRequestOutMessage message) else none
  else if tag = 5294 then (ContingencyBroadcastMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.contingencyBroadcastMessage message) else none
  else if tag = 5745 then (CollateralUserStatusChangeResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.collateralUserStatusChangeResponseMessage message) else none
  else if tag = 5739 then (UserTradeModifyCancelStatusChangeResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.userTradeModifyCancelStatusChangeResponseMessage message) else none
  else if tag = 5428 then (UserAddressUnlockConfirmMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.userAddressUnlockConfirmMessage message) else none
  else if tag = 5483 then (UserAddressUnlockApproveMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.userAddressUnlockApproveMessage message) else none
  else if tag = 5484 then (UserAddressUnlockApproveMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.userAddressUnlockApproveMessage5484 message) else none
  else if tag = 4506 then (GiveupConfirmationMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.giveupConfirmationMessage message) else none
  else if tag = 4507 then (GiveupConfirmationMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.giveupConfirmationMessage4507 message) else none
  else if tag = 2075 then (OrderCancellationConfirmationMessage.decode bytes).map fun message => .orderCancellationConfirmationMessage message
  else if tag = 1776 then (ExchangePortfolioResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.exchangePortfolioResponseMessage message) else none
  else if tag = 2302 then (ErrorResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.errorResponseMessage message) else none
  else if tag = 5717 then (BranchOrderValueLimitUpdateResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.branchOrderValueLimitUpdateResponseMessage message) else none
  else if tag = 5741 then (ResetUserPasswordResponseMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.resetUserPasswordResponseMessage message) else none
  else if tag = 2322 then (InvalidMessageLengthResponseMessage.decode bytes).map fun message => .invalidMessageLengthResponseMessage message
  else if tag = 5441 then (TradeInquiryMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.tradeInquiryMessage message) else none
  else if tag = 2223 then (TradeInquiryMessage.decode bytes).bind fun (message, rest) => if rest.isEmpty then some (.tradeInquiryMessage2223 message) else none
  else none

theorem decode_encode (message : ServerMessagePayload) :
    decode (tag message) (encode message) = some message := by
  cases message with
  | signOnRequestOutMessage message => simp [decode, encode, tag, SignOnRequestOutMessage.decode_encode_nil]
  | signOnRequestOutMessage5585 message => simp [decode, encode, tag, SignOnRequestOutMessage.decode_encode_nil]
  | signOffRequestOutMessage message => simp [decode, encode, tag, SignOffRequestOutMessage.decode_encode_nil]
  | systemInformationOutMessage message => simp [decode, encode, tag, SystemInformationOutMessage.decode_encode_nil]
  | systemInformationOutMessage7321 message => simp [decode, encode, tag, SystemInformationOutMessage.decode_encode_nil]
  | gatewayRouterResponseMessage message => simp [decode, encode, tag, GatewayRouterResponseMessage.decode_encode]
  | updateLocalDatabaseHeaderMessage message => simp [decode, encode, tag, UpdateLocalDatabaseHeaderMessage.decode_encode_nil]
  | updateLocalDatabaseTrailerMessage message => simp [decode, encode, tag, UpdateLocalDatabaseTrailerMessage.decode_encode_nil]
  | updateLocalDatabaseDataMessage message => simp [decode, encode, tag, UpdateLocalDatabaseDataMessage.decode_encode]
  | headerRecordMessage message => simp [decode, encode, tag, HeaderRecordMessage.decode_encode_nil]
  | messageRecordMessage message => simp [decode, encode, tag, MessageRecordMessage.decode_encode]
  | trailerRecordMessage message => simp [decode, encode, tag, TrailerRecordMessage.decode_encode_nil]
  | orderConfirmationMessage message => simp [decode, encode, tag, OrderConfirmationMessage.decode_encode_nil]
  | orderModificationConfirmationMessage message => simp [decode, encode, tag, OrderModificationConfirmationMessage.decode_encode_nil]
  | orderResponseMessage message => simp [decode, encode, tag, OrderResponseMessage.decode_encode_nil]
  | orderResponseMessage2042 message => simp [decode, encode, tag, OrderResponseMessage.decode_encode_nil]
  | orderResponseMessage2072 message => simp [decode, encode, tag, OrderResponseMessage.decode_encode_nil]
  | orderResponseMessage2170 message => simp [decode, encode, tag, OrderResponseMessage.decode_encode_nil]
  | orderResponseMessage2231 message => simp [decode, encode, tag, OrderResponseMessage.decode_encode_nil]
  | orderResponseMessage9002 message => simp [decode, encode, tag, OrderResponseMessage.decode_encode_nil]
  | orderResponseMessage2008 message => simp [decode, encode, tag, OrderResponseMessage.decode_encode_nil]
  | orderResponseMessage2009 message => simp [decode, encode, tag, OrderResponseMessage.decode_encode_nil]
  | orderResponseMessage2076 message => simp [decode, encode, tag, OrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2125 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2126 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2127 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2130 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2131 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2132 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2133 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2136 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2154 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2155 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage2156 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | spreadOrderResponseMessage9004 message => simp [decode, encode, tag, SpreadOrderResponseMessage.decode_encode_nil]
  | tradeConfirmationMessage message => simp [decode, encode, tag, TradeConfirmationMessage.decode_encode_nil]
  | tradeConfirmationMessage2212 message => simp [decode, encode, tag, TradeConfirmationMessage.decode_encode_nil]
  | tradeConfirmationMessage2282 message => simp [decode, encode, tag, TradeConfirmationMessage.decode_encode_nil]
  | tradeConfirmationMessage2286 message => simp [decode, encode, tag, TradeConfirmationMessage.decode_encode_nil]
  | tradeConfirmationMessage2287 message => simp [decode, encode, tag, TradeConfirmationMessage.decode_encode_nil]
  | tradeConfirmationMessage2288 message => simp [decode, encode, tag, TradeConfirmationMessage.decode_encode_nil]
  | userOrderLimitUpdateMessage message => simp [decode, encode, tag, UserOrderLimitUpdateMessage.decode_encode_nil]
  | dealerLimitUpdateMessage message => simp [decode, encode, tag, DealerLimitUpdateMessage.decode_encode_nil]
  | spreadOrderLimitUpdateMessage message => simp [decode, encode, tag, SpreadOrderLimitUpdateMessage.decode_encode_nil]
  | controlMessageToTraderMessage message => simp [decode, encode, tag, ControlMessageToTraderMessage.decode_encode_nil]
  | marketStatisticsReportMessage message => simp [decode, encode, tag, MarketStatisticsReportMessage.decode_encode_nil]
  | enhancedMarketStatisticsReportMessage message => simp [decode, encode, tag, EnhancedMarketStatisticsReportMessage.decode_encode_nil]
  | marketIndexReportMessage message => simp [decode, encode, tag, MarketIndexReportMessage.decode_encode_nil]
  | industryIndexReportMessage message => simp [decode, encode, tag, IndustryIndexReportMessage.decode_encode_nil]
  | sectorIndexReportMessage message => simp [decode, encode, tag, SectorIndexReportMessage.decode_encode_nil]
  | spreadBhavcopyMessage message => simp [decode, encode, tag, SpreadBhavcopyMessage.decode_encode_nil]
  | globalIndicesMessage message => simp [decode, encode, tag, GlobalIndicesMessage.decode_encode_nil]
  | globalContractsMessage message => simp [decode, encode, tag, GlobalContractsMessage.decode_encode_nil]
  | secureBoxRegistrationResponseOutMessage message => simp [decode, encode, tag, SecureBoxRegistrationResponseOutMessage.decode_encode_nil]
  | boxSignOnRequestOutMessage message => simp [decode, encode, tag, BoxSignOnRequestOutMessage.decode_encode_nil]
  | contingencyBroadcastMessage message => simp [decode, encode, tag, ContingencyBroadcastMessage.decode_encode_nil]
  | collateralUserStatusChangeResponseMessage message => simp [decode, encode, tag, CollateralUserStatusChangeResponseMessage.decode_encode_nil]
  | userTradeModifyCancelStatusChangeResponseMessage message => simp [decode, encode, tag, UserTradeModifyCancelStatusChangeResponseMessage.decode_encode_nil]
  | userAddressUnlockConfirmMessage message => simp [decode, encode, tag, UserAddressUnlockConfirmMessage.decode_encode_nil]
  | userAddressUnlockApproveMessage message => simp [decode, encode, tag, UserAddressUnlockApproveMessage.decode_encode_nil]
  | userAddressUnlockApproveMessage5484 message => simp [decode, encode, tag, UserAddressUnlockApproveMessage.decode_encode_nil]
  | giveupConfirmationMessage message => simp [decode, encode, tag, GiveupConfirmationMessage.decode_encode_nil]
  | giveupConfirmationMessage4507 message => simp [decode, encode, tag, GiveupConfirmationMessage.decode_encode_nil]
  | orderCancellationConfirmationMessage message => simp [decode, encode, tag, OrderCancellationConfirmationMessage.decode_encode]
  | exchangePortfolioResponseMessage message => simp [decode, encode, tag, ExchangePortfolioResponseMessage.decode_encode_nil]
  | errorResponseMessage message => simp [decode, encode, tag, ErrorResponseMessage.decode_encode_nil]
  | branchOrderValueLimitUpdateResponseMessage message => simp [decode, encode, tag, BranchOrderValueLimitUpdateResponseMessage.decode_encode_nil]
  | resetUserPasswordResponseMessage message => simp [decode, encode, tag, ResetUserPasswordResponseMessage.decode_encode_nil]
  | invalidMessageLengthResponseMessage message => simp [decode, encode, tag, InvalidMessageLengthResponseMessage.decode_encode]
  | tradeInquiryMessage message => simp [decode, encode, tag, TradeInquiryMessage.decode_encode_nil]
  | tradeInquiryMessage2223 message => simp [decode, encode, tag, TradeInquiryMessage.decode_encode_nil]

end ServerMessagePayload

/-- Server Message: the body, which the record carries with the proof it fits its frame -/
structure ServerMessageBody where
  logTime : BitVec 32
  alphaChar : Alpha 2
  traderId : BitVec 32
  errorCode : BitVec 16
  headerTimestamp : BitVec 64
  timeStamp1 : BitVec 64
  timeStamp2 : BitVec 64
  serverMessagePayload : ServerMessagePayload
  deriving DecidableEq, Repr

namespace ServerMessageBody

def encodeBody (message : ServerMessageBody) : List UInt8 :=
  ServerMessagePayload.encode message.serverMessagePayload

def decodeBody (transactionCode : BitVec 16) (logTime : BitVec 32) (alphaChar : Alpha 2) (traderId : BitVec 32) (errorCode : BitVec 16) (headerTimestamp : BitVec 64) (timeStamp1 : BitVec 64) (timeStamp2 : BitVec 64) (bytes : List UInt8) : Option ServerMessageBody := do
  let serverMessagePayload ← ServerMessagePayload.decode transactionCode bytes
  pure { logTime, alphaChar, traderId, errorCode, headerTimestamp, timeStamp1, timeStamp2, serverMessagePayload }

theorem decodeBody_encodeBody (message : ServerMessageBody) : decodeBody (ServerMessagePayload.tag message.serverMessagePayload) message.logTime message.alphaChar message.traderId message.errorCode message.headerTimestamp message.timeStamp1 message.timeStamp2 (encodeBody message) = some message := by
  unfold decodeBody encodeBody
  rw [ServerMessagePayload.decode_encode, some_bind]
  rfl

end ServerMessageBody

/-- Server Message: the body with the proof its encoding fits Message Length, whose 2 bytes no bound of the fields fits -/
abbrev ServerMessage := Fitting ServerMessageBody.encodeBody 40 65536

namespace ServerMessage

def encode (message : ServerMessage) : List UInt8 :=
  encodeUInt 2 (ServerMessagePayload.tag message.val.serverMessagePayload)
    ++ (encodeUInt 4 message.val.logTime
    ++ (Alpha.encode message.val.alphaChar
    ++ (encodeUInt 4 message.val.traderId
    ++ (encodeUInt 2 message.val.errorCode
    ++ (encodeUInt 8 message.val.headerTimestamp
    ++ (encodeUInt 8 message.val.timeStamp1
    ++ (encodeUInt 8 message.val.timeStamp2
    ++ (encodeFramed 2 40 ServerMessageBody.encodeBody message.val))))))))

def decode (bytes : List UInt8) : Option (ServerMessage × List UInt8) := do
  let (transactionCode, bytes) ← decodeUInt 2 bytes
  let (logTime, bytes) ← decodeUInt 4 bytes
  let (alphaChar, bytes) ← Alpha.decode 2 bytes
  let (traderId, bytes) ← decodeUInt 4 bytes
  let (errorCode, bytes) ← decodeUInt 2 bytes
  let (headerTimestamp, bytes) ← decodeUInt 8 bytes
  let (timeStamp1, bytes) ← decodeUInt 8 bytes
  let (timeStamp2, bytes) ← decodeUInt 8 bytes
  decodeFittingAll 2 40 ServerMessageBody.encodeBody (ServerMessageBody.decodeBody transactionCode logTime alphaChar traderId errorCode headerTimestamp timeStamp1 timeStamp2) bytes

@[simp] theorem decode_encode (message : ServerMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  exact decodeFittingAll_encodeFramed 2 40 ServerMessageBody.encodeBody (ServerMessageBody.decodeBody (ServerMessagePayload.tag message.val.serverMessagePayload) message.val.logTime message.val.alphaChar message.val.traderId message.val.errorCode message.val.headerTimestamp message.val.timeStamp1 message.val.timeStamp2) message (ServerMessageBody.decodeBody_encodeBody message.val) rest

theorem encode_length_pos (message : ServerMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, Alpha.encode_length, List.length_append, ← Nat.add_assoc, encodeFramed_length]
  omega

/-- The most bytes an encoding can take: what the prefix can count, by the fit the message carries -/
theorem encode_length_le (message : ServerMessage) : (encode message).length ≤ 65535 := by
  have fits := message.fits
  unfold encode
  simp only [encodeUInt_length, Alpha.encode_length, List.length_append, ← Nat.add_assoc, encodeFramed_length]
  omega

end ServerMessage

/-- Server Packet -/
structure ServerPacket where
  serverMessage : List ServerMessage
  deriving DecidableEq, Repr

namespace ServerPacket

def encode (message : ServerPacket) : List UInt8 :=
  encodeMany ServerMessage.encode message.serverMessage

def decode (bytes : List UInt8) : Option ServerPacket := do
  let serverMessage ← decodeAll ServerMessage.decode bytes.length bytes
  pure { serverMessage }

theorem decode_encode (message : ServerPacket) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeAll_encodeMany ServerMessage.encode ServerMessage.decode ServerMessage.decode_encode ServerMessage.encode_length_pos message.serverMessage _ (encodeMany_length_ge ServerMessage.encode ServerMessage.encode_length_pos message.serverMessage), some_bind]
  rfl

end ServerPacket

end Omi.NseNsefoOrderentryNnfV951Server
