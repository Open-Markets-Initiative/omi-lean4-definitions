import Wire

/-!
# Binance Fix Api v1.2

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: Message's Message Length is written from its body but not checked on decode, since the body
has no bound the prefix must fit; the body is read by its content

License: MIT No Attribution
-/

namespace Omi.BinanceBinancespotFixapiSbeV12

/-- Exec Type: one byte code -/
def ExecType.codes : List UInt8 :=
  [0x30, 0x34, 0x35, 0x38, 0x46, 0x43, 0x7E]

inductive ExecType where
  | new -- New
  | canceled -- Canceled
  | replaced -- Replaced
  | rejected -- Rejected
  | trade -- Trade
  | expired -- Expired
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ ExecType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ExecType

def toByte : ExecType → UInt8
  | .new => 0x30
  | .canceled => 0x34
  | .replaced => 0x35
  | .rejected => 0x38
  | .trade => 0x46
  | .expired => 0x43
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ExecType :=
  if byte = 0x30 then .new
  else if byte = 0x34 then .canceled
  else if byte = 0x35 then .replaced
  else if byte = 0x38 then .rejected
  else if byte = 0x46 then .trade
  else if byte = 0x43 then .expired
  else .nonRepresentable

def ofByte (byte : UInt8) : ExecType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ExecType) : ofByte value.toByte = value := by
  cases value with
  | new => decide
  | canceled => decide
  | replaced => decide
  | rejected => decide
  | trade => decide
  | expired => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ExecType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ExecType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ExecType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ExecType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ExecType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ExecType

/-- Ord Status: one byte code -/
def OrdStatus.codes : List UInt8 :=
  [0x30, 0x31, 0x32, 0x34, 0x36, 0x38, 0x41, 0x43, 0x7E]

inductive OrdStatus where
  | new -- New
  | partiallyFilled -- Partially Filled
  | filled -- Filled
  | canceled -- Canceled
  | pendingCancel -- Pending Cancel
  | rejected -- Rejected
  | pendingNew -- Pending New
  | expired -- Expired
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ OrdStatus.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace OrdStatus

def toByte : OrdStatus → UInt8
  | .new => 0x30
  | .partiallyFilled => 0x31
  | .filled => 0x32
  | .canceled => 0x34
  | .pendingCancel => 0x36
  | .rejected => 0x38
  | .pendingNew => 0x41
  | .expired => 0x43
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : OrdStatus :=
  if byte = 0x30 then .new
  else if byte = 0x31 then .partiallyFilled
  else if byte = 0x32 then .filled
  else if byte = 0x34 then .canceled
  else if byte = 0x36 then .pendingCancel
  else if byte = 0x38 then .rejected
  else if byte = 0x41 then .pendingNew
  else if byte = 0x43 then .expired
  else .nonRepresentable

def ofByte (byte : UInt8) : OrdStatus :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : OrdStatus) : ofByte value.toByte = value := by
  cases value with
  | new => decide
  | partiallyFilled => decide
  | filled => decide
  | canceled => decide
  | pendingCancel => decide
  | rejected => decide
  | pendingNew => decide
  | expired => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : OrdStatus) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (OrdStatus × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : OrdStatus) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : OrdStatus) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : OrdStatus) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end OrdStatus

/-- Ord Type: one byte code -/
def OrdType.codes : List UInt8 :=
  [0x31, 0x32, 0x33, 0x34, 0x50, 0x7E]

inductive OrdType where
  | market -- Market
  | limit -- Limit
  | stop -- Stop
  | stopLimit -- Stop Limit
  | pegged -- Pegged
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ OrdType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace OrdType

def toByte : OrdType → UInt8
  | .market => 0x31
  | .limit => 0x32
  | .stop => 0x33
  | .stopLimit => 0x34
  | .pegged => 0x50
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : OrdType :=
  if byte = 0x31 then .market
  else if byte = 0x32 then .limit
  else if byte = 0x33 then .stop
  else if byte = 0x34 then .stopLimit
  else if byte = 0x50 then .pegged
  else .nonRepresentable

def ofByte (byte : UInt8) : OrdType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : OrdType) : ofByte value.toByte = value := by
  cases value with
  | market => decide
  | limit => decide
  | stop => decide
  | stopLimit => decide
  | pegged => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : OrdType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (OrdType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : OrdType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : OrdType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : OrdType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end OrdType

/-- Side: one byte code -/
def Side.codes : List UInt8 :=
  [0x31, 0x32, 0x7E]

inductive Side where
  | buy -- Buy
  | sell -- Sell
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ Side.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace Side

def toByte : Side → UInt8
  | .buy => 0x31
  | .sell => 0x32
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : Side :=
  if byte = 0x31 then .buy
  else if byte = 0x32 then .sell
  else .nonRepresentable

def ofByte (byte : UInt8) : Side :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : Side) : ofByte value.toByte = value := by
  cases value with
  | buy => decide
  | sell => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : Side) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (Side × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : Side) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : Side) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : Side) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end Side

/-- Exec Inst: one byte code -/
def ExecInst.codes : List UInt8 :=
  [0x36, 0x7E]

inductive ExecInst where
  | participateDontInitiate -- Participate Dont Initiate
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ ExecInst.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ExecInst

def toByte : ExecInst → UInt8
  | .participateDontInitiate => 0x36
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ExecInst :=
  if byte = 0x36 then .participateDontInitiate
  else .nonRepresentable

def ofByte (byte : UInt8) : ExecInst :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ExecInst) : ofByte value.toByte = value := by
  cases value with
  | participateDontInitiate => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ExecInst) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ExecInst × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ExecInst) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ExecInst) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ExecInst) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ExecInst

/-- Trigger Type: one byte code -/
def TriggerType.codes : List UInt8 :=
  [0x34, 0x7E]

inductive TriggerType where
  | priceMovement -- Price Movement
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ TriggerType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TriggerType

def toByte : TriggerType → UInt8
  | .priceMovement => 0x34
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TriggerType :=
  if byte = 0x34 then .priceMovement
  else .nonRepresentable

def ofByte (byte : UInt8) : TriggerType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TriggerType) : ofByte value.toByte = value := by
  cases value with
  | priceMovement => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TriggerType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TriggerType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TriggerType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TriggerType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TriggerType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TriggerType

/-- Trigger Action: one byte code -/
def TriggerAction.codes : List UInt8 :=
  [0x31, 0x7E]

inductive TriggerAction where
  | activate -- Activate
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ TriggerAction.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TriggerAction

def toByte : TriggerAction → UInt8
  | .activate => 0x31
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TriggerAction :=
  if byte = 0x31 then .activate
  else .nonRepresentable

def ofByte (byte : UInt8) : TriggerAction :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TriggerAction) : ofByte value.toByte = value := by
  cases value with
  | activate => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TriggerAction) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TriggerAction × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TriggerAction) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TriggerAction) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TriggerAction) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TriggerAction

/-- Trigger Price Type: one byte code -/
def TriggerPriceType.codes : List UInt8 :=
  [0x32, 0x7E]

inductive TriggerPriceType where
  | lastTrade -- Last Trade
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ TriggerPriceType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TriggerPriceType

def toByte : TriggerPriceType → UInt8
  | .lastTrade => 0x32
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TriggerPriceType :=
  if byte = 0x32 then .lastTrade
  else .nonRepresentable

def ofByte (byte : UInt8) : TriggerPriceType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TriggerPriceType) : ofByte value.toByte = value := by
  cases value with
  | lastTrade => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TriggerPriceType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TriggerPriceType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TriggerPriceType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TriggerPriceType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TriggerPriceType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TriggerPriceType

/-- Trigger Price Direction: one byte code -/
def TriggerPriceDirection.codes : List UInt8 :=
  [0x55, 0x44, 0x7E]

inductive TriggerPriceDirection where
  | up -- Up
  | down -- Down
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ TriggerPriceDirection.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TriggerPriceDirection

def toByte : TriggerPriceDirection → UInt8
  | .up => 0x55
  | .down => 0x44
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TriggerPriceDirection :=
  if byte = 0x55 then .up
  else if byte = 0x44 then .down
  else .nonRepresentable

def ofByte (byte : UInt8) : TriggerPriceDirection :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TriggerPriceDirection) : ofByte value.toByte = value := by
  cases value with
  | up => decide
  | down => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TriggerPriceDirection) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TriggerPriceDirection × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TriggerPriceDirection) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TriggerPriceDirection) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TriggerPriceDirection) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TriggerPriceDirection

/-- Peg Price Type: one byte code -/
def PegPriceType.codes : List UInt8 :=
  [0x34, 0x35, 0x7E]

inductive PegPriceType where
  | marketPeg -- Market Peg
  | primaryPeg -- Primary Peg
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ PegPriceType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace PegPriceType

def toByte : PegPriceType → UInt8
  | .marketPeg => 0x34
  | .primaryPeg => 0x35
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : PegPriceType :=
  if byte = 0x34 then .marketPeg
  else if byte = 0x35 then .primaryPeg
  else .nonRepresentable

def ofByte (byte : UInt8) : PegPriceType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : PegPriceType) : ofByte value.toByte = value := by
  cases value with
  | marketPeg => decide
  | primaryPeg => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : PegPriceType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (PegPriceType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : PegPriceType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : PegPriceType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : PegPriceType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end PegPriceType

/-- Peg Offset Type: one byte code -/
def PegOffsetType.codes : List UInt8 :=
  [0x33, 0x7E]

inductive PegOffsetType where
  | priceTier -- Price Tier
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ PegOffsetType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace PegOffsetType

def toByte : PegOffsetType → UInt8
  | .priceTier => 0x33
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : PegOffsetType :=
  if byte = 0x33 then .priceTier
  else .nonRepresentable

def ofByte (byte : UInt8) : PegOffsetType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : PegOffsetType) : ofByte value.toByte = value := by
  cases value with
  | priceTier => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : PegOffsetType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (PegOffsetType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : PegOffsetType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : PegOffsetType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : PegOffsetType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end PegOffsetType

/-- Time In Force: one byte code -/
def TimeInForce.codes : List UInt8 :=
  [0x31, 0x33, 0x34, 0x7E]

inductive TimeInForce where
  | goodTillCancel -- Good Till Cancel
  | immediateOrCancel -- Immediate Or Cancel
  | fillOrKill -- Fill Or Kill
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ TimeInForce.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TimeInForce

def toByte : TimeInForce → UInt8
  | .goodTillCancel => 0x31
  | .immediateOrCancel => 0x33
  | .fillOrKill => 0x34
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TimeInForce :=
  if byte = 0x31 then .goodTillCancel
  else if byte = 0x33 then .immediateOrCancel
  else if byte = 0x34 then .fillOrKill
  else .nonRepresentable

def ofByte (byte : UInt8) : TimeInForce :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TimeInForce) : ofByte value.toByte = value := by
  cases value with
  | goodTillCancel => decide
  | immediateOrCancel => decide
  | fillOrKill => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TimeInForce) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TimeInForce × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TimeInForce) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TimeInForce) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TimeInForce) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TimeInForce

/-- Order Capacity: one byte code -/
def OrderCapacity.codes : List UInt8 :=
  [0x41, 0x50, 0x7E]

inductive OrderCapacity where
  | agency -- Agency
  | principal -- Principal
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ OrderCapacity.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace OrderCapacity

def toByte : OrderCapacity → UInt8
  | .agency => 0x41
  | .principal => 0x50
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : OrderCapacity :=
  if byte = 0x41 then .agency
  else if byte = 0x50 then .principal
  else .nonRepresentable

def ofByte (byte : UInt8) : OrderCapacity :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : OrderCapacity) : ofByte value.toByte = value := by
  cases value with
  | agency => decide
  | principal => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : OrderCapacity) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (OrderCapacity × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : OrderCapacity) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : OrderCapacity) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : OrderCapacity) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end OrderCapacity

/-- Self Trade Prevention Mode: one byte code -/
def SelfTradePreventionMode.codes : List UInt8 :=
  [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x7E]

inductive SelfTradePreventionMode where
  | none_ -- None
  | expireTaker -- Expire Taker
  | expireMaker -- Expire Maker
  | expireBoth -- Expire Both
  | decrement -- Decrement
  | transfer -- Transfer
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ SelfTradePreventionMode.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SelfTradePreventionMode

def toByte : SelfTradePreventionMode → UInt8
  | .none_ => 0x31
  | .expireTaker => 0x32
  | .expireMaker => 0x33
  | .expireBoth => 0x34
  | .decrement => 0x35
  | .transfer => 0x36
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : SelfTradePreventionMode :=
  if byte = 0x31 then .none_
  else if byte = 0x32 then .expireTaker
  else if byte = 0x33 then .expireMaker
  else if byte = 0x34 then .expireBoth
  else if byte = 0x35 then .decrement
  else if byte = 0x36 then .transfer
  else .nonRepresentable

def ofByte (byte : UInt8) : SelfTradePreventionMode :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SelfTradePreventionMode) : ofByte value.toByte = value := by
  cases value with
  | none_ => decide
  | expireTaker => decide
  | expireMaker => decide
  | expireBoth => decide
  | decrement => decide
  | transfer => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SelfTradePreventionMode) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SelfTradePreventionMode × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SelfTradePreventionMode) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SelfTradePreventionMode) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SelfTradePreventionMode) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SelfTradePreventionMode

/-- Match Type: one byte code -/
def MatchType.codes : List UInt8 :=
  [0x31, 0x34, 0x7E]

inductive MatchType where
  | onePartyTradeReport -- One Party Trade Report
  | autoMatch -- Auto Match
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ MatchType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MatchType

def toByte : MatchType → UInt8
  | .onePartyTradeReport => 0x31
  | .autoMatch => 0x34
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MatchType :=
  if byte = 0x31 then .onePartyTradeReport
  else if byte = 0x34 then .autoMatch
  else .nonRepresentable

def ofByte (byte : UInt8) : MatchType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MatchType) : ofByte value.toByte = value := by
  cases value with
  | onePartyTradeReport => decide
  | autoMatch => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MatchType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MatchType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MatchType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MatchType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MatchType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MatchType

/-- Effective Self Trade Prevention Mode: one byte code -/
def EffectiveSelfTradePreventionMode.codes : List UInt8 :=
  [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x7E]

inductive EffectiveSelfTradePreventionMode where
  | none_ -- None
  | expireTaker -- Expire Taker
  | expireMaker -- Expire Maker
  | expireBoth -- Expire Both
  | decrement -- Decrement
  | transfer -- Transfer
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ EffectiveSelfTradePreventionMode.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace EffectiveSelfTradePreventionMode

def toByte : EffectiveSelfTradePreventionMode → UInt8
  | .none_ => 0x31
  | .expireTaker => 0x32
  | .expireMaker => 0x33
  | .expireBoth => 0x34
  | .decrement => 0x35
  | .transfer => 0x36
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : EffectiveSelfTradePreventionMode :=
  if byte = 0x31 then .none_
  else if byte = 0x32 then .expireTaker
  else if byte = 0x33 then .expireMaker
  else if byte = 0x34 then .expireBoth
  else if byte = 0x35 then .decrement
  else if byte = 0x36 then .transfer
  else .nonRepresentable

def ofByte (byte : UInt8) : EffectiveSelfTradePreventionMode :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : EffectiveSelfTradePreventionMode) : ofByte value.toByte = value := by
  cases value with
  | none_ => decide
  | expireTaker => decide
  | expireMaker => decide
  | expireBoth => decide
  | decrement => decide
  | transfer => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : EffectiveSelfTradePreventionMode) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (EffectiveSelfTradePreventionMode × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : EffectiveSelfTradePreventionMode) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : EffectiveSelfTradePreventionMode) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : EffectiveSelfTradePreventionMode) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end EffectiveSelfTradePreventionMode

/-- Cxl Rej Response To: one byte code -/
def CxlRejResponseTo.codes : List UInt8 :=
  [0x31, 0x7E]

inductive CxlRejResponseTo where
  | orderCancelRequest -- Order Cancel Request
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ CxlRejResponseTo.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace CxlRejResponseTo

def toByte : CxlRejResponseTo → UInt8
  | .orderCancelRequest => 0x31
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : CxlRejResponseTo :=
  if byte = 0x31 then .orderCancelRequest
  else .nonRepresentable

def ofByte (byte : UInt8) : CxlRejResponseTo :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : CxlRejResponseTo) : ofByte value.toByte = value := by
  cases value with
  | orderCancelRequest => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : CxlRejResponseTo) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (CxlRejResponseTo × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : CxlRejResponseTo) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : CxlRejResponseTo) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : CxlRejResponseTo) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end CxlRejResponseTo

/-- List Trigger Type: one byte code -/
def ListTriggerType.codes : List UInt8 :=
  [0x31, 0x32, 0x33, 0x7E]

inductive ListTriggerType where
  | activated -- Activated
  | partiallyFilled -- Partially Filled
  | filled -- Filled
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ ListTriggerType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ListTriggerType

def toByte : ListTriggerType → UInt8
  | .activated => 0x31
  | .partiallyFilled => 0x32
  | .filled => 0x33
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ListTriggerType :=
  if byte = 0x31 then .activated
  else if byte = 0x32 then .partiallyFilled
  else if byte = 0x33 then .filled
  else .nonRepresentable

def ofByte (byte : UInt8) : ListTriggerType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ListTriggerType) : ofByte value.toByte = value := by
  cases value with
  | activated => decide
  | partiallyFilled => decide
  | filled => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ListTriggerType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ListTriggerType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ListTriggerType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ListTriggerType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ListTriggerType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ListTriggerType

/-- List Trigger Action: one byte code -/
def ListTriggerAction.codes : List UInt8 :=
  [0x31, 0x32, 0x7E]

inductive ListTriggerAction where
  | release -- Release
  | cancel -- Cancel
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ ListTriggerAction.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace ListTriggerAction

def toByte : ListTriggerAction → UInt8
  | .release => 0x31
  | .cancel => 0x32
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : ListTriggerAction :=
  if byte = 0x31 then .release
  else if byte = 0x32 then .cancel
  else .nonRepresentable

def ofByte (byte : UInt8) : ListTriggerAction :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : ListTriggerAction) : ofByte value.toByte = value := by
  cases value with
  | release => decide
  | cancel => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : ListTriggerAction) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (ListTriggerAction × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : ListTriggerAction) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : ListTriggerAction) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : ListTriggerAction) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end ListTriggerAction

/-- Mass Cancel Request Type: one byte code -/
def MassCancelRequestType.codes : List UInt8 :=
  [0x31, 0x7E]

inductive MassCancelRequestType where
  | cancelSymbolOrders -- Cancel Symbol Orders
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ MassCancelRequestType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MassCancelRequestType

def toByte : MassCancelRequestType → UInt8
  | .cancelSymbolOrders => 0x31
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MassCancelRequestType :=
  if byte = 0x31 then .cancelSymbolOrders
  else .nonRepresentable

def ofByte (byte : UInt8) : MassCancelRequestType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MassCancelRequestType) : ofByte value.toByte = value := by
  cases value with
  | cancelSymbolOrders => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MassCancelRequestType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MassCancelRequestType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MassCancelRequestType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MassCancelRequestType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MassCancelRequestType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MassCancelRequestType

/-- Mass Cancel Response: one byte code -/
def MassCancelResponse.codes : List UInt8 :=
  [0x30, 0x31, 0x7E]

inductive MassCancelResponse where
  | cancelRequestRejected -- Cancel Request Rejected
  | cancelSymbolOrders -- Cancel Symbol Orders
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ MassCancelResponse.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MassCancelResponse

def toByte : MassCancelResponse → UInt8
  | .cancelRequestRejected => 0x30
  | .cancelSymbolOrders => 0x31
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MassCancelResponse :=
  if byte = 0x30 then .cancelRequestRejected
  else if byte = 0x31 then .cancelSymbolOrders
  else .nonRepresentable

def ofByte (byte : UInt8) : MassCancelResponse :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MassCancelResponse) : ofByte value.toByte = value := by
  cases value with
  | cancelRequestRejected => decide
  | cancelSymbolOrders => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MassCancelResponse) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MassCancelResponse × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MassCancelResponse) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MassCancelResponse) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MassCancelResponse) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MassCancelResponse

/-- Limit Type: one byte code -/
def LimitType.codes : List UInt8 :=
  [0x31, 0x32, 0x33, 0x7E]

inductive LimitType where
  | orderLimit -- Order Limit
  | messageLimit -- Message Limit
  | subscriptionLimit -- Subscription Limit
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ LimitType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace LimitType

def toByte : LimitType → UInt8
  | .orderLimit => 0x31
  | .messageLimit => 0x32
  | .subscriptionLimit => 0x33
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : LimitType :=
  if byte = 0x31 then .orderLimit
  else if byte = 0x32 then .messageLimit
  else if byte = 0x33 then .subscriptionLimit
  else .nonRepresentable

def ofByte (byte : UInt8) : LimitType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : LimitType) : ofByte value.toByte = value := by
  cases value with
  | orderLimit => decide
  | messageLimit => decide
  | subscriptionLimit => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : LimitType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (LimitType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : LimitType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : LimitType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : LimitType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end LimitType

/-- Limit Reset Interval Resolution: one byte code -/
def LimitResetIntervalResolution.codes : List UInt8 :=
  [0x73, 0x6D, 0x68, 0x64, 0x7E]

inductive LimitResetIntervalResolution where
  | second -- Second
  | minute -- Minute
  | hour -- Hour
  | day -- Day
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ LimitResetIntervalResolution.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace LimitResetIntervalResolution

def toByte : LimitResetIntervalResolution → UInt8
  | .second => 0x73
  | .minute => 0x6D
  | .hour => 0x68
  | .day => 0x64
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : LimitResetIntervalResolution :=
  if byte = 0x73 then .second
  else if byte = 0x6D then .minute
  else if byte = 0x68 then .hour
  else if byte = 0x64 then .day
  else .nonRepresentable

def ofByte (byte : UInt8) : LimitResetIntervalResolution :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : LimitResetIntervalResolution) : ofByte value.toByte = value := by
  cases value with
  | second => decide
  | minute => decide
  | hour => decide
  | day => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : LimitResetIntervalResolution) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (LimitResetIntervalResolution × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : LimitResetIntervalResolution) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : LimitResetIntervalResolution) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : LimitResetIntervalResolution) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end LimitResetIntervalResolution

/-- Subscription Request Type: one byte code -/
def SubscriptionRequestType.codes : List UInt8 :=
  [0x31, 0x32, 0x7E]

inductive SubscriptionRequestType where
  | subscribe -- Subscribe
  | unsubscribe -- Unsubscribe
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ SubscriptionRequestType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SubscriptionRequestType

def toByte : SubscriptionRequestType → UInt8
  | .subscribe => 0x31
  | .unsubscribe => 0x32
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : SubscriptionRequestType :=
  if byte = 0x31 then .subscribe
  else if byte = 0x32 then .unsubscribe
  else .nonRepresentable

def ofByte (byte : UInt8) : SubscriptionRequestType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SubscriptionRequestType) : ofByte value.toByte = value := by
  cases value with
  | subscribe => decide
  | unsubscribe => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SubscriptionRequestType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SubscriptionRequestType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SubscriptionRequestType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SubscriptionRequestType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SubscriptionRequestType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SubscriptionRequestType

/-- Md Entry Type: one byte code -/
def MdEntryType.codes : List UInt8 :=
  [0x30, 0x31, 0x32, 0x7E]

inductive MdEntryType where
  | bid -- Bid
  | offer -- Offer
  | trade -- Trade
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ MdEntryType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MdEntryType

def toByte : MdEntryType → UInt8
  | .bid => 0x30
  | .offer => 0x31
  | .trade => 0x32
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MdEntryType :=
  if byte = 0x30 then .bid
  else if byte = 0x31 then .offer
  else if byte = 0x32 then .trade
  else .nonRepresentable

def ofByte (byte : UInt8) : MdEntryType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MdEntryType) : ofByte value.toByte = value := by
  cases value with
  | bid => decide
  | offer => decide
  | trade => decide
  | nonRepresentable => decide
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

/-- Md Req Rej Reason: one byte code -/
def MdReqRejReason.codes : List UInt8 :=
  [0x31, 0x32, 0x7E]

inductive MdReqRejReason where
  | duplicateMdReqId -- Duplicate Md Req Id
  | tooManySubscriptions -- Too Many Subscriptions
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ MdReqRejReason.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MdReqRejReason

def toByte : MdReqRejReason → UInt8
  | .duplicateMdReqId => 0x31
  | .tooManySubscriptions => 0x32
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MdReqRejReason :=
  if byte = 0x31 then .duplicateMdReqId
  else if byte = 0x32 then .tooManySubscriptions
  else .nonRepresentable

def ofByte (byte : UInt8) : MdReqRejReason :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MdReqRejReason) : ofByte value.toByte = value := by
  cases value with
  | duplicateMdReqId => decide
  | tooManySubscriptions => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MdReqRejReason) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MdReqRejReason × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MdReqRejReason) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MdReqRejReason) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MdReqRejReason) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MdReqRejReason

/-- Aggressor Side: one byte code -/
def AggressorSide.codes : List UInt8 :=
  [0x31, 0x32, 0x7E]

inductive AggressorSide where
  | buy -- Buy
  | sell -- Sell
  | nonRepresentable -- Non Representable
  | unlisted (byte : { byte : UInt8 // byte ∉ AggressorSide.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace AggressorSide

def toByte : AggressorSide → UInt8
  | .buy => 0x31
  | .sell => 0x32
  | .nonRepresentable => 0x7E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : AggressorSide :=
  if byte = 0x31 then .buy
  else if byte = 0x32 then .sell
  else .nonRepresentable

def ofByte (byte : UInt8) : AggressorSide :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : AggressorSide) : ofByte value.toByte = value := by
  cases value with
  | buy => decide
  | sell => decide
  | nonRepresentable => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : AggressorSide) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (AggressorSide × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : AggressorSide) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : AggressorSide) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : AggressorSide) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end AggressorSide

/-- Test Req Id -/
structure TestReqId where
  testReqIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace TestReqId

def encode (message : TestReqId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.testReqIdData.val.length)
    ++ (encodeMany Byte.encode message.testReqIdData.val)

def decode (bytes : List UInt8) : Option (TestReqId × List UInt8) := do
  let (testReqIdLength, bytes) ← decodeUInt 1 bytes
  let (testReqIdData_, bytes) ← decodeMany Byte.decode testReqIdLength.toNat bytes
  if fits_testReqIdData : testReqIdData_.length < 256 ^ 1 then
    pure ({ testReqIdData := ⟨testReqIdData_, fits_testReqIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : TestReqId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : TestReqId) : (encode message).length ≤ 256 := by
  have bound_testReqIdData := message.testReqIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : TestReqId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.testReqIdData.length_lt]
  rfl

end TestReqId

/-- Heartbeat Message -/
structure HeartbeatMessage where
  testReqId : TestReqId
  deriving DecidableEq, Repr

namespace HeartbeatMessage

def encode (message : HeartbeatMessage) : List UInt8 :=
  TestReqId.encode message.testReqId

def decode (bytes : List UInt8) : Option (HeartbeatMessage × List UInt8) := do
  let (testReqId, bytes) ← TestReqId.decode bytes
  pure ({ testReqId }, bytes)

theorem encode_length_pos (message : HeartbeatMessage) : (encode message).length > 0 := by
  have positive := TestReqId.encode_length_pos message.testReqId
  unfold encode
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : HeartbeatMessage) : (encode message).length ≤ 256 := by
  have bound_testReqId := TestReqId.encode_length_le message.testReqId
  unfold encode
  omega

@[simp] theorem decode_encode (message : HeartbeatMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [TestReqId.decode_encode, some_bind]
  rfl

end HeartbeatMessage

/-- Test Request Message -/
structure TestRequestMessage where
  testReqId : TestReqId
  deriving DecidableEq, Repr

namespace TestRequestMessage

def encode (message : TestRequestMessage) : List UInt8 :=
  TestReqId.encode message.testReqId

def decode (bytes : List UInt8) : Option (TestRequestMessage × List UInt8) := do
  let (testReqId, bytes) ← TestReqId.decode bytes
  pure ({ testReqId }, bytes)

theorem encode_length_pos (message : TestRequestMessage) : (encode message).length > 0 := by
  have positive := TestReqId.encode_length_pos message.testReqId
  unfold encode
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : TestRequestMessage) : (encode message).length ≤ 256 := by
  have bound_testReqId := TestReqId.encode_length_le message.testReqId
  unfold encode
  omega

@[simp] theorem decode_encode (message : TestRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [TestReqId.decode_encode, some_bind]
  rfl

end TestRequestMessage

/-- Ref Msg Type -/
structure RefMsgType where
  refMsgTypeData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace RefMsgType

def encode (message : RefMsgType) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.refMsgTypeData.val.length)
    ++ (encodeMany Byte.encode message.refMsgTypeData.val)

def decode (bytes : List UInt8) : Option (RefMsgType × List UInt8) := do
  let (refMsgTypeLength, bytes) ← decodeUInt 1 bytes
  let (refMsgTypeData_, bytes) ← decodeMany Byte.decode refMsgTypeLength.toNat bytes
  if fits_refMsgTypeData : refMsgTypeData_.length < 256 ^ 1 then
    pure ({ refMsgTypeData := ⟨refMsgTypeData_, fits_refMsgTypeData⟩ }, bytes)
  else none

theorem encode_length_pos (message : RefMsgType) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : RefMsgType) : (encode message).length ≤ 256 := by
  have bound_refMsgTypeData := message.refMsgTypeData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : RefMsgType) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.refMsgTypeData.length_lt]
  rfl

end RefMsgType

/-- Text -/
structure Text where
  textData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace Text

def encode (message : Text) : List UInt8 :=
  encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.textData.val.length)
    ++ (encodeMany Byte.encode message.textData.val)

def decode (bytes : List UInt8) : Option (Text × List UInt8) := do
  let (textLength, bytes) ← decodeUIntLE 2 bytes
  let (textData_, bytes) ← decodeMany Byte.decode textLength.toNat bytes
  if fits_textData : textData_.length < 256 ^ 2 then
    pure ({ textData := ⟨textData_, fits_textData⟩ }, bytes)
  else none

theorem encode_length_pos (message : Text) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Text) : (encode message).length ≤ 65537 := by
  have bound_textData := message.textData.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : Text) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.textData.length_lt]
  rfl

end Text

/-- Reject Message -/
structure RejectMessage where
  refSeqNum : BitVec 32
  refTagId : BitVec 32
  sessionRejectReason : BitVec 8
  errorCodeOptional : BitVec 32
  refMsgType : RefMsgType
  text : Text
  deriving DecidableEq, Repr

namespace RejectMessage

def encode (message : RejectMessage) : List UInt8 :=
  encodeUIntLE 4 message.refSeqNum
    ++ (encodeUIntLE 4 message.refTagId
    ++ (encodeUInt 1 message.sessionRejectReason
    ++ (encodeUIntLE 4 message.errorCodeOptional
    ++ (RefMsgType.encode message.refMsgType
    ++ (Text.encode message.text)))))

def decode (bytes : List UInt8) : Option (RejectMessage × List UInt8) := do
  let (refSeqNum, bytes) ← decodeUIntLE 4 bytes
  let (refTagId, bytes) ← decodeUIntLE 4 bytes
  let (sessionRejectReason, bytes) ← decodeUInt 1 bytes
  let (errorCodeOptional, bytes) ← decodeUIntLE 4 bytes
  let (refMsgType, bytes) ← RefMsgType.decode bytes
  let (text, bytes) ← Text.decode bytes
  pure ({ refSeqNum, refTagId, sessionRejectReason, errorCodeOptional, refMsgType, text }, bytes)

theorem encode_length_pos (message : RejectMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : RejectMessage) : (encode message).length ≤ 65806 := by
  have bound_refMsgType := RefMsgType.encode_length_le message.refMsgType
  have bound_text := Text.encode_length_le message.text
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : RejectMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, RefMsgType.decode_encode, some_bind]
  dsimp only
  rw [Text.decode_encode, some_bind]
  rfl

end RejectMessage

/-- Logout Message -/
structure LogoutMessage where
  text : Text
  deriving DecidableEq, Repr

namespace LogoutMessage

def encode (message : LogoutMessage) : List UInt8 :=
  Text.encode message.text

def decode (bytes : List UInt8) : Option (LogoutMessage × List UInt8) := do
  let (text, bytes) ← Text.decode bytes
  pure ({ text }, bytes)

theorem encode_length_pos (message : LogoutMessage) : (encode message).length > 0 := by
  have positive := Text.encode_length_pos message.text
  unfold encode
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : LogoutMessage) : (encode message).length ≤ 65537 := by
  have bound_text := Text.encode_length_le message.text
  unfold encode
  omega

@[simp] theorem decode_encode (message : LogoutMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [Text.decode_encode, some_bind]
  rfl

end LogoutMessage

/-- Cl Ord Id -/
structure ClOrdId where
  clOrdIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace ClOrdId

def encode (message : ClOrdId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.clOrdIdData.val.length)
    ++ (encodeMany Byte.encode message.clOrdIdData.val)

def decode (bytes : List UInt8) : Option (ClOrdId × List UInt8) := do
  let (clOrdIdLength, bytes) ← decodeUInt 1 bytes
  let (clOrdIdData_, bytes) ← decodeMany Byte.decode clOrdIdLength.toNat bytes
  if fits_clOrdIdData : clOrdIdData_.length < 256 ^ 1 then
    pure ({ clOrdIdData := ⟨clOrdIdData_, fits_clOrdIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : ClOrdId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ClOrdId) : (encode message).length ≤ 256 := by
  have bound_clOrdIdData := message.clOrdIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : ClOrdId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.clOrdIdData.length_lt]
  rfl

end ClOrdId

/-- Symbol -/
structure Symbol where
  symbolData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace Symbol

def encode (message : Symbol) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.symbolData.val.length)
    ++ (encodeMany Byte.encode message.symbolData.val)

def decode (bytes : List UInt8) : Option (Symbol × List UInt8) := do
  let (symbolLength, bytes) ← decodeUInt 1 bytes
  let (symbolData_, bytes) ← decodeMany Byte.decode symbolLength.toNat bytes
  if fits_symbolData : symbolData_.length < 256 ^ 1 then
    pure ({ symbolData := ⟨symbolData_, fits_symbolData⟩ }, bytes)
  else none

theorem encode_length_pos (message : Symbol) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Symbol) : (encode message).length ≤ 256 := by
  have bound_symbolData := message.symbolData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : Symbol) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.symbolData.length_lt]
  rfl

end Symbol

/-- Error Text -/
structure ErrorText where
  errorTextData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace ErrorText

def encode (message : ErrorText) : List UInt8 :=
  encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.errorTextData.val.length)
    ++ (encodeMany Byte.encode message.errorTextData.val)

def decode (bytes : List UInt8) : Option (ErrorText × List UInt8) := do
  let (errorTextLength, bytes) ← decodeUIntLE 2 bytes
  let (errorTextData_, bytes) ← decodeMany Byte.decode errorTextLength.toNat bytes
  if fits_errorTextData : errorTextData_.length < 256 ^ 2 then
    pure ({ errorTextData := ⟨errorTextData_, fits_errorTextData⟩ }, bytes)
  else none

theorem encode_length_pos (message : ErrorText) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ErrorText) : (encode message).length ≤ 65537 := by
  have bound_errorTextData := message.errorTextData.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : ErrorText) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.errorTextData.length_lt]
  rfl

end ErrorText

/-- Execution Report Ack Message -/
structure ExecutionReportAckMessage where
  orderId : BitVec 64
  listId : BitVec 64
  transactTimeOptional : BitVec 64
  execType : ExecType
  ordStatus : OrdStatus
  ordRejReason : BitVec 8
  errorCodeOptional : BitVec 32
  clOrdId : ClOrdId
  symbol : Symbol
  errorText : ErrorText
  deriving DecidableEq, Repr

namespace ExecutionReportAckMessage

def encode (message : ExecutionReportAckMessage) : List UInt8 :=
  encodeUIntLE 8 message.orderId
    ++ (encodeUIntLE 8 message.listId
    ++ (encodeUIntLE 8 message.transactTimeOptional
    ++ (ExecType.encode message.execType
    ++ (OrdStatus.encode message.ordStatus
    ++ (encodeUInt 1 message.ordRejReason
    ++ (encodeUIntLE 4 message.errorCodeOptional
    ++ (ClOrdId.encode message.clOrdId
    ++ (Symbol.encode message.symbol
    ++ (ErrorText.encode message.errorText)))))))))

def decode (bytes : List UInt8) : Option (ExecutionReportAckMessage × List UInt8) := do
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  let (listId, bytes) ← decodeUIntLE 8 bytes
  let (transactTimeOptional, bytes) ← decodeUIntLE 8 bytes
  let (execType, bytes) ← ExecType.decode bytes
  let (ordStatus, bytes) ← OrdStatus.decode bytes
  let (ordRejReason, bytes) ← decodeUInt 1 bytes
  let (errorCodeOptional, bytes) ← decodeUIntLE 4 bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  let (errorText, bytes) ← ErrorText.decode bytes
  pure ({ orderId, listId, transactTimeOptional, execType, ordStatus, ordRejReason, errorCodeOptional, clOrdId, symbol, errorText }, bytes)

theorem encode_length_pos (message : ExecutionReportAckMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ExecutionReportAckMessage) : (encode message).length ≤ 66080 := by
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_symbol := Symbol.encode_length_le message.symbol
  have bound_errorText := ErrorText.encode_length_le message.errorText
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, ExecType.encode_length, OrdStatus.encode_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : ExecutionReportAckMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, ExecType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, OrdStatus.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Symbol.decode_encode, some_bind]
  dsimp only
  rw [ErrorText.decode_encode, some_bind]
  rfl

end ExecutionReportAckMessage

/-- Misc Fee Curr -/
structure MiscFeeCurr where
  miscFeeCurrData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace MiscFeeCurr

def encode (message : MiscFeeCurr) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.miscFeeCurrData.val.length)
    ++ (encodeMany Byte.encode message.miscFeeCurrData.val)

def decode (bytes : List UInt8) : Option (MiscFeeCurr × List UInt8) := do
  let (miscFeeCurrLength, bytes) ← decodeUInt 1 bytes
  let (miscFeeCurrData_, bytes) ← decodeMany Byte.decode miscFeeCurrLength.toNat bytes
  if fits_miscFeeCurrData : miscFeeCurrData_.length < 256 ^ 1 then
    pure ({ miscFeeCurrData := ⟨miscFeeCurrData_, fits_miscFeeCurrData⟩ }, bytes)
  else none

theorem encode_length_pos (message : MiscFeeCurr) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MiscFeeCurr) : (encode message).length ≤ 256 := by
  have bound_miscFeeCurrData := message.miscFeeCurrData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : MiscFeeCurr) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.miscFeeCurrData.length_lt]
  rfl

end MiscFeeCurr

/-- Execution Report Message Misc Fees Group -/
structure ExecutionReportMessageMiscFeesGroup where
  exponent : BitVec 8
  miscFeeAmt : BitVec 64
  miscFeeType : BitVec 8
  miscFeeCurr : MiscFeeCurr
  deriving DecidableEq, Repr

namespace ExecutionReportMessageMiscFeesGroup

def encode (message : ExecutionReportMessageMiscFeesGroup) : List UInt8 :=
  encodeUInt 1 message.exponent
    ++ (encodeUIntLE 8 message.miscFeeAmt
    ++ (encodeUInt 1 message.miscFeeType
    ++ (MiscFeeCurr.encode message.miscFeeCurr)))

def decode (bytes : List UInt8) : Option (ExecutionReportMessageMiscFeesGroup × List UInt8) := do
  let (exponent, bytes) ← decodeUInt 1 bytes
  let (miscFeeAmt, bytes) ← decodeUIntLE 8 bytes
  let (miscFeeType, bytes) ← decodeUInt 1 bytes
  let (miscFeeCurr, bytes) ← MiscFeeCurr.decode bytes
  pure ({ exponent, miscFeeAmt, miscFeeType, miscFeeCurr }, bytes)

theorem encode_length_pos (message : ExecutionReportMessageMiscFeesGroup) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ExecutionReportMessageMiscFeesGroup) : (encode message).length ≤ 266 := by
  have bound_miscFeeCurr := MiscFeeCurr.encode_length_le message.miscFeeCurr
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : ExecutionReportMessageMiscFeesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [MiscFeeCurr.decode_encode, some_bind]
  rfl

end ExecutionReportMessageMiscFeesGroup

/-- Execution Report Message Misc Fees Groups -/
structure ExecutionReportMessageMiscFeesGroups where
  blockLengthUint8 : BitVec 8
  executionReportMessageMiscFeesGroup : Bounded 2 ExecutionReportMessageMiscFeesGroup
  deriving DecidableEq, Repr

namespace ExecutionReportMessageMiscFeesGroups

def encode (message : ExecutionReportMessageMiscFeesGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.executionReportMessageMiscFeesGroup.val.length)
    ++ (encodeMany ExecutionReportMessageMiscFeesGroup.encode message.executionReportMessageMiscFeesGroup.val))

def decode (bytes : List UInt8) : Option (ExecutionReportMessageMiscFeesGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint16, bytes) ← decodeUIntLE 2 bytes
  let (executionReportMessageMiscFeesGroup_, bytes) ← decodeMany ExecutionReportMessageMiscFeesGroup.decode numInGroupUint16.toNat bytes
  if fits_executionReportMessageMiscFeesGroup : executionReportMessageMiscFeesGroup_.length < 256 ^ 2 then
    pure ({ blockLengthUint8, executionReportMessageMiscFeesGroup := ⟨executionReportMessageMiscFeesGroup_, fits_executionReportMessageMiscFeesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : ExecutionReportMessageMiscFeesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ExecutionReportMessageMiscFeesGroups) : (encode message).length ≤ 17432313 := by
  have bound_executionReportMessageMiscFeesGroup := message.executionReportMessageMiscFeesGroup.length_lt
  have bound_executionReportMessageMiscFeesGroup_items := encodeMany_length_le ExecutionReportMessageMiscFeesGroup.encode 266 ExecutionReportMessageMiscFeesGroup.encode_length_le message.executionReportMessageMiscFeesGroup.val
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : ExecutionReportMessageMiscFeesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 ExecutionReportMessageMiscFeesGroup.encode ExecutionReportMessageMiscFeesGroup.decode ExecutionReportMessageMiscFeesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.executionReportMessageMiscFeesGroup.length_lt]
  rfl

end ExecutionReportMessageMiscFeesGroups

/-- Orig Cl Ord Id -/
structure OrigClOrdId where
  origClOrdIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace OrigClOrdId

def encode (message : OrigClOrdId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.origClOrdIdData.val.length)
    ++ (encodeMany Byte.encode message.origClOrdIdData.val)

def decode (bytes : List UInt8) : Option (OrigClOrdId × List UInt8) := do
  let (origClOrdIdLength, bytes) ← decodeUInt 1 bytes
  let (origClOrdIdData_, bytes) ← decodeMany Byte.decode origClOrdIdLength.toNat bytes
  if fits_origClOrdIdData : origClOrdIdData_.length < 256 ^ 1 then
    pure ({ origClOrdIdData := ⟨origClOrdIdData_, fits_origClOrdIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : OrigClOrdId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OrigClOrdId) : (encode message).length ≤ 256 := by
  have bound_origClOrdIdData := message.origClOrdIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : OrigClOrdId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.origClOrdIdData.length_lt]
  rfl

end OrigClOrdId

/-- Secondary Symbol -/
structure SecondarySymbol where
  secondarySymbolData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace SecondarySymbol

def encode (message : SecondarySymbol) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.secondarySymbolData.val.length)
    ++ (encodeMany Byte.encode message.secondarySymbolData.val)

def decode (bytes : List UInt8) : Option (SecondarySymbol × List UInt8) := do
  let (secondarySymbolLength, bytes) ← decodeUInt 1 bytes
  let (secondarySymbolData_, bytes) ← decodeMany Byte.decode secondarySymbolLength.toNat bytes
  if fits_secondarySymbolData : secondarySymbolData_.length < 256 ^ 1 then
    pure ({ secondarySymbolData := ⟨secondarySymbolData_, fits_secondarySymbolData⟩ }, bytes)
  else none

theorem encode_length_pos (message : SecondarySymbol) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SecondarySymbol) : (encode message).length ≤ 256 := by
  have bound_secondarySymbolData := message.secondarySymbolData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : SecondarySymbol) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.secondarySymbolData.length_lt]
  rfl

end SecondarySymbol

/-- Counter Symbol -/
structure CounterSymbol where
  counterSymbolData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace CounterSymbol

def encode (message : CounterSymbol) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.counterSymbolData.val.length)
    ++ (encodeMany Byte.encode message.counterSymbolData.val)

def decode (bytes : List UInt8) : Option (CounterSymbol × List UInt8) := do
  let (counterSymbolLength, bytes) ← decodeUInt 1 bytes
  let (counterSymbolData_, bytes) ← decodeMany Byte.decode counterSymbolLength.toNat bytes
  if fits_counterSymbolData : counterSymbolData_.length < 256 ^ 1 then
    pure ({ counterSymbolData := ⟨counterSymbolData_, fits_counterSymbolData⟩ }, bytes)
  else none

theorem encode_length_pos (message : CounterSymbol) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : CounterSymbol) : (encode message).length ≤ 256 := by
  have bound_counterSymbolData := message.counterSymbolData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : CounterSymbol) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.counterSymbolData.length_lt]
  rfl

end CounterSymbol

/-- Execution Report Message -/
structure ExecutionReportMessage where
  priceExponent : BitVec 8
  qtyExponent : BitVec 8
  execId : BitVec 64
  orderId : BitVec 64
  orderQtyOptional : BitVec 64
  ordType : OrdType
  side : Side
  execInst : ExecInst
  price : BitVec 64
  triggerType : TriggerType
  triggerAction : TriggerAction
  triggerPrice : BitVec 64
  triggerPriceType : TriggerPriceType
  triggerPriceDirection : TriggerPriceDirection
  triggerTrailingDeltaBips : BitVec 64
  pegOffsetValue : BitVec 8
  pegPriceType : PegPriceType
  pegMoveType : BitVec 8
  pegOffsetType : PegOffsetType
  peggedPrice : BitVec 64
  timeInForce : TimeInForce
  transactTimeOptional : BitVec 64
  orderCreationTime : BitVec 64
  maxFloor : BitVec 64
  listId : BitVec 64
  cashOrderQty : BitVec 64
  targetStrategy : BitVec 32
  strategyId : BitVec 64
  orderCapacity : OrderCapacity
  selfTradePreventionMode : SelfTradePreventionMode
  execType : ExecType
  cumQty : BitVec 64
  leavesQty : BitVec 64
  cumQuoteQty : BitVec 64
  aggressorIndicator : BitVec 8
  tradeIdOptional : BitVec 64
  lastPx : BitVec 64
  lastQty : BitVec 64
  ordStatus : OrdStatus
  secondaryOrderId : BitVec 64
  secondaryExternalAccountId : BitVec 64
  allocId : BitVec 64
  matchType : MatchType
  workingFloor : BitVec 8
  workingIndicator : BitVec 8
  workingTime : BitVec 64
  trailingTime : BitVec 64
  preventedMatchId : BitVec 64
  preventedExecutionPrice : BitVec 64
  preventedExecutionQty : BitVec 64
  tradeGroupId : BitVec 64
  counterOrderId : BitVec 64
  preventedQty : BitVec 64
  lastPreventedQty : BitVec 64
  sor : BitVec 8
  ordRejReason : BitVec 8
  errorCodeOptional : BitVec 32
  expiryReason : BitVec 8
  quoteNotionalLimit : BitVec 64
  effectiveSelfTradePreventionMode : EffectiveSelfTradePreventionMode
  executionReportMessageMiscFeesGroups : ExecutionReportMessageMiscFeesGroups
  clOrdId : ClOrdId
  origClOrdId : OrigClOrdId
  symbol : Symbol
  secondarySymbol : SecondarySymbol
  counterSymbol : CounterSymbol
  errorText : ErrorText
  deriving DecidableEq, Repr

namespace ExecutionReportMessage

def encode (message : ExecutionReportMessage) : List UInt8 :=
  encodeUInt 1 message.priceExponent
    ++ (encodeUInt 1 message.qtyExponent
    ++ (encodeUIntLE 8 message.execId
    ++ (encodeUIntLE 8 message.orderId
    ++ (encodeUIntLE 8 message.orderQtyOptional
    ++ (OrdType.encode message.ordType
    ++ (Side.encode message.side
    ++ (ExecInst.encode message.execInst
    ++ (encodeUIntLE 8 message.price
    ++ (TriggerType.encode message.triggerType
    ++ (TriggerAction.encode message.triggerAction
    ++ (encodeUIntLE 8 message.triggerPrice
    ++ (TriggerPriceType.encode message.triggerPriceType
    ++ (TriggerPriceDirection.encode message.triggerPriceDirection
    ++ (encodeUIntLE 8 message.triggerTrailingDeltaBips
    ++ (encodeUInt 1 message.pegOffsetValue
    ++ (PegPriceType.encode message.pegPriceType
    ++ (encodeUInt 1 message.pegMoveType
    ++ (PegOffsetType.encode message.pegOffsetType
    ++ (encodeUIntLE 8 message.peggedPrice
    ++ (TimeInForce.encode message.timeInForce
    ++ (encodeUIntLE 8 message.transactTimeOptional
    ++ (encodeUIntLE 8 message.orderCreationTime
    ++ (encodeUIntLE 8 message.maxFloor
    ++ (encodeUIntLE 8 message.listId
    ++ (encodeUIntLE 8 message.cashOrderQty
    ++ (encodeUIntLE 4 message.targetStrategy
    ++ (encodeUIntLE 8 message.strategyId
    ++ (OrderCapacity.encode message.orderCapacity
    ++ (SelfTradePreventionMode.encode message.selfTradePreventionMode
    ++ (ExecType.encode message.execType
    ++ (encodeUIntLE 8 message.cumQty
    ++ (encodeUIntLE 8 message.leavesQty
    ++ (encodeUIntLE 8 message.cumQuoteQty
    ++ (encodeUInt 1 message.aggressorIndicator
    ++ (encodeUIntLE 8 message.tradeIdOptional
    ++ (encodeUIntLE 8 message.lastPx
    ++ (encodeUIntLE 8 message.lastQty
    ++ (OrdStatus.encode message.ordStatus
    ++ (encodeUIntLE 8 message.secondaryOrderId
    ++ (encodeUIntLE 8 message.secondaryExternalAccountId
    ++ (encodeUIntLE 8 message.allocId
    ++ (MatchType.encode message.matchType
    ++ (encodeUInt 1 message.workingFloor
    ++ (encodeUInt 1 message.workingIndicator
    ++ (encodeUIntLE 8 message.workingTime
    ++ (encodeUIntLE 8 message.trailingTime
    ++ (encodeUIntLE 8 message.preventedMatchId
    ++ (encodeUIntLE 8 message.preventedExecutionPrice
    ++ (encodeUIntLE 8 message.preventedExecutionQty
    ++ (encodeUIntLE 8 message.tradeGroupId
    ++ (encodeUIntLE 8 message.counterOrderId
    ++ (encodeUIntLE 8 message.preventedQty
    ++ (encodeUIntLE 8 message.lastPreventedQty
    ++ (encodeUInt 1 message.sor
    ++ (encodeUInt 1 message.ordRejReason
    ++ (encodeUIntLE 4 message.errorCodeOptional
    ++ (encodeUInt 1 message.expiryReason
    ++ (encodeUIntLE 8 message.quoteNotionalLimit
    ++ (EffectiveSelfTradePreventionMode.encode message.effectiveSelfTradePreventionMode
    ++ (ExecutionReportMessageMiscFeesGroups.encode message.executionReportMessageMiscFeesGroups
    ++ (ClOrdId.encode message.clOrdId
    ++ (OrigClOrdId.encode message.origClOrdId
    ++ (Symbol.encode message.symbol
    ++ (SecondarySymbol.encode message.secondarySymbol
    ++ (CounterSymbol.encode message.counterSymbol
    ++ (ErrorText.encode message.errorText))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (ExecutionReportMessage × List UInt8) := do
  let (priceExponent, bytes) ← decodeUInt 1 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (execId, bytes) ← decodeUIntLE 8 bytes
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  let (orderQtyOptional, bytes) ← decodeUIntLE 8 bytes
  let (ordType, bytes) ← OrdType.decode bytes
  let (side, bytes) ← Side.decode bytes
  let (execInst, bytes) ← ExecInst.decode bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (triggerType, bytes) ← TriggerType.decode bytes
  let (triggerAction, bytes) ← TriggerAction.decode bytes
  let (triggerPrice, bytes) ← decodeUIntLE 8 bytes
  let (triggerPriceType, bytes) ← TriggerPriceType.decode bytes
  let (triggerPriceDirection, bytes) ← TriggerPriceDirection.decode bytes
  let (triggerTrailingDeltaBips, bytes) ← decodeUIntLE 8 bytes
  let (pegOffsetValue, bytes) ← decodeUInt 1 bytes
  let (pegPriceType, bytes) ← PegPriceType.decode bytes
  let (pegMoveType, bytes) ← decodeUInt 1 bytes
  let (pegOffsetType, bytes) ← PegOffsetType.decode bytes
  let (peggedPrice, bytes) ← decodeUIntLE 8 bytes
  let (timeInForce, bytes) ← TimeInForce.decode bytes
  let (transactTimeOptional, bytes) ← decodeUIntLE 8 bytes
  let (orderCreationTime, bytes) ← decodeUIntLE 8 bytes
  let (maxFloor, bytes) ← decodeUIntLE 8 bytes
  let (listId, bytes) ← decodeUIntLE 8 bytes
  let (cashOrderQty, bytes) ← decodeUIntLE 8 bytes
  let (targetStrategy, bytes) ← decodeUIntLE 4 bytes
  let (strategyId, bytes) ← decodeUIntLE 8 bytes
  let (orderCapacity, bytes) ← OrderCapacity.decode bytes
  let (selfTradePreventionMode, bytes) ← SelfTradePreventionMode.decode bytes
  let (execType, bytes) ← ExecType.decode bytes
  let (cumQty, bytes) ← decodeUIntLE 8 bytes
  let (leavesQty, bytes) ← decodeUIntLE 8 bytes
  let (cumQuoteQty, bytes) ← decodeUIntLE 8 bytes
  let (aggressorIndicator, bytes) ← decodeUInt 1 bytes
  let (tradeIdOptional, bytes) ← decodeUIntLE 8 bytes
  let (lastPx, bytes) ← decodeUIntLE 8 bytes
  let (lastQty, bytes) ← decodeUIntLE 8 bytes
  let (ordStatus, bytes) ← OrdStatus.decode bytes
  let (secondaryOrderId, bytes) ← decodeUIntLE 8 bytes
  let (secondaryExternalAccountId, bytes) ← decodeUIntLE 8 bytes
  let (allocId, bytes) ← decodeUIntLE 8 bytes
  let (matchType, bytes) ← MatchType.decode bytes
  let (workingFloor, bytes) ← decodeUInt 1 bytes
  let (workingIndicator, bytes) ← decodeUInt 1 bytes
  let (workingTime, bytes) ← decodeUIntLE 8 bytes
  let (trailingTime, bytes) ← decodeUIntLE 8 bytes
  let (preventedMatchId, bytes) ← decodeUIntLE 8 bytes
  let (preventedExecutionPrice, bytes) ← decodeUIntLE 8 bytes
  let (preventedExecutionQty, bytes) ← decodeUIntLE 8 bytes
  let (tradeGroupId, bytes) ← decodeUIntLE 8 bytes
  let (counterOrderId, bytes) ← decodeUIntLE 8 bytes
  let (preventedQty, bytes) ← decodeUIntLE 8 bytes
  let (lastPreventedQty, bytes) ← decodeUIntLE 8 bytes
  let (sor, bytes) ← decodeUInt 1 bytes
  let (ordRejReason, bytes) ← decodeUInt 1 bytes
  let (errorCodeOptional, bytes) ← decodeUIntLE 4 bytes
  let (expiryReason, bytes) ← decodeUInt 1 bytes
  let (quoteNotionalLimit, bytes) ← decodeUIntLE 8 bytes
  let (effectiveSelfTradePreventionMode, bytes) ← EffectiveSelfTradePreventionMode.decode bytes
  let (executionReportMessageMiscFeesGroups, bytes) ← ExecutionReportMessageMiscFeesGroups.decode bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (origClOrdId, bytes) ← OrigClOrdId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  let (secondarySymbol, bytes) ← SecondarySymbol.decode bytes
  let (counterSymbol, bytes) ← CounterSymbol.decode bytes
  let (errorText, bytes) ← ErrorText.decode bytes
  pure ({ priceExponent, qtyExponent, execId, orderId, orderQtyOptional, ordType, side, execInst, price, triggerType, triggerAction, triggerPrice, triggerPriceType, triggerPriceDirection, triggerTrailingDeltaBips, pegOffsetValue, pegPriceType, pegMoveType, pegOffsetType, peggedPrice, timeInForce, transactTimeOptional, orderCreationTime, maxFloor, listId, cashOrderQty, targetStrategy, strategyId, orderCapacity, selfTradePreventionMode, execType, cumQty, leavesQty, cumQuoteQty, aggressorIndicator, tradeIdOptional, lastPx, lastQty, ordStatus, secondaryOrderId, secondaryExternalAccountId, allocId, matchType, workingFloor, workingIndicator, workingTime, trailingTime, preventedMatchId, preventedExecutionPrice, preventedExecutionQty, tradeGroupId, counterOrderId, preventedQty, lastPreventedQty, sor, ordRejReason, errorCodeOptional, expiryReason, quoteNotionalLimit, effectiveSelfTradePreventionMode, executionReportMessageMiscFeesGroups, clOrdId, origClOrdId, symbol, secondarySymbol, counterSymbol, errorText }, bytes)

theorem encode_length_pos (message : ExecutionReportMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ExecutionReportMessage) : (encode message).length ≤ 17499420 := by
  have bound_executionReportMessageMiscFeesGroups := ExecutionReportMessageMiscFeesGroups.encode_length_le message.executionReportMessageMiscFeesGroups
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_origClOrdId := OrigClOrdId.encode_length_le message.origClOrdId
  have bound_symbol := Symbol.encode_length_le message.symbol
  have bound_secondarySymbol := SecondarySymbol.encode_length_le message.secondarySymbol
  have bound_counterSymbol := CounterSymbol.encode_length_le message.counterSymbol
  have bound_errorText := ErrorText.encode_length_le message.errorText
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length, OrdType.encode_length, Side.encode_length, ExecInst.encode_length, TriggerType.encode_length, TriggerAction.encode_length, TriggerPriceType.encode_length, TriggerPriceDirection.encode_length, PegPriceType.encode_length, PegOffsetType.encode_length, TimeInForce.encode_length, OrderCapacity.encode_length, SelfTradePreventionMode.encode_length, ExecType.encode_length, OrdStatus.encode_length, MatchType.encode_length, EffectiveSelfTradePreventionMode.encode_length]
  omega

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : ExecutionReportMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrdType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Side.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ExecInst.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerAction.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerPriceType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerPriceDirection.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, PegPriceType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, PegOffsetType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TimeInForce.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrderCapacity.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SelfTradePreventionMode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ExecType.decode_encode, some_bind]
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
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrdStatus.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, MatchType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, EffectiveSelfTradePreventionMode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ExecutionReportMessageMiscFeesGroups.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, OrigClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Symbol.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SecondarySymbol.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, CounterSymbol.decode_encode, some_bind]
  dsimp only
  rw [ErrorText.decode_encode, some_bind]
  rfl

end ExecutionReportMessage

/-- Orig Cl List Id -/
structure OrigClListId where
  origClListIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace OrigClListId

def encode (message : OrigClListId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.origClListIdData.val.length)
    ++ (encodeMany Byte.encode message.origClListIdData.val)

def decode (bytes : List UInt8) : Option (OrigClListId × List UInt8) := do
  let (origClListIdLength, bytes) ← decodeUInt 1 bytes
  let (origClListIdData_, bytes) ← decodeMany Byte.decode origClListIdLength.toNat bytes
  if fits_origClListIdData : origClListIdData_.length < 256 ^ 1 then
    pure ({ origClListIdData := ⟨origClListIdData_, fits_origClListIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : OrigClListId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OrigClListId) : (encode message).length ≤ 256 := by
  have bound_origClListIdData := message.origClListIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : OrigClListId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.origClListIdData.length_lt]
  rfl

end OrigClListId

/-- Order Cancel Reject Message -/
structure OrderCancelRejectMessage where
  orderId : BitVec 64
  listId : BitVec 64
  cancelRestrictions : BitVec 8
  cxlRejResponseTo : CxlRejResponseTo
  errorCode : BitVec 32
  clOrdId : ClOrdId
  origClOrdId : OrigClOrdId
  origClListId : OrigClListId
  symbol : Symbol
  errorText : ErrorText
  deriving DecidableEq, Repr

namespace OrderCancelRejectMessage

def encode (message : OrderCancelRejectMessage) : List UInt8 :=
  encodeUIntLE 8 message.orderId
    ++ (encodeUIntLE 8 message.listId
    ++ (encodeUInt 1 message.cancelRestrictions
    ++ (CxlRejResponseTo.encode message.cxlRejResponseTo
    ++ (encodeUIntLE 4 message.errorCode
    ++ (ClOrdId.encode message.clOrdId
    ++ (OrigClOrdId.encode message.origClOrdId
    ++ (OrigClListId.encode message.origClListId
    ++ (Symbol.encode message.symbol
    ++ (ErrorText.encode message.errorText)))))))))

def decode (bytes : List UInt8) : Option (OrderCancelRejectMessage × List UInt8) := do
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  let (listId, bytes) ← decodeUIntLE 8 bytes
  let (cancelRestrictions, bytes) ← decodeUInt 1 bytes
  let (cxlRejResponseTo, bytes) ← CxlRejResponseTo.decode bytes
  let (errorCode, bytes) ← decodeUIntLE 4 bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (origClOrdId, bytes) ← OrigClOrdId.decode bytes
  let (origClListId, bytes) ← OrigClListId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  let (errorText, bytes) ← ErrorText.decode bytes
  pure ({ orderId, listId, cancelRestrictions, cxlRejResponseTo, errorCode, clOrdId, origClOrdId, origClListId, symbol, errorText }, bytes)

theorem encode_length_pos (message : OrderCancelRejectMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OrderCancelRejectMessage) : (encode message).length ≤ 66583 := by
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_origClOrdId := OrigClOrdId.encode_length_le message.origClOrdId
  have bound_origClListId := OrigClListId.encode_length_le message.origClListId
  have bound_symbol := Symbol.encode_length_le message.symbol
  have bound_errorText := ErrorText.encode_length_le message.errorText
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, CxlRejResponseTo.encode_length]
  omega

@[simp] theorem decode_encode (message : OrderCancelRejectMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, CxlRejResponseTo.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, OrigClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, OrigClListId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Symbol.decode_encode, some_bind]
  dsimp only
  rw [ErrorText.decode_encode, some_bind]
  rfl

end OrderCancelRejectMessage

/-- Cancel Cl Ord Id -/
structure CancelClOrdId where
  cancelClOrdIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace CancelClOrdId

def encode (message : CancelClOrdId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.cancelClOrdIdData.val.length)
    ++ (encodeMany Byte.encode message.cancelClOrdIdData.val)

def decode (bytes : List UInt8) : Option (CancelClOrdId × List UInt8) := do
  let (cancelClOrdIdLength, bytes) ← decodeUInt 1 bytes
  let (cancelClOrdIdData_, bytes) ← decodeMany Byte.decode cancelClOrdIdLength.toNat bytes
  if fits_cancelClOrdIdData : cancelClOrdIdData_.length < 256 ^ 1 then
    pure ({ cancelClOrdIdData := ⟨cancelClOrdIdData_, fits_cancelClOrdIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : CancelClOrdId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : CancelClOrdId) : (encode message).length ≤ 256 := by
  have bound_cancelClOrdIdData := message.cancelClOrdIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : CancelClOrdId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.cancelClOrdIdData.length_lt]
  rfl

end CancelClOrdId

/-- Order Cancel Request And New Order Single Message -/
structure OrderCancelRequestAndNewOrderSingleMessage where
  orderCancelRequestAndNewOrderSingleMode : BitVec 8
  orderRateLimitExceededMode : BitVec 8
  orderId : BitVec 64
  cancelRestrictions : BitVec 8
  priceExponent : BitVec 8
  qtyExponent : BitVec 8
  orderQtyOptional : BitVec 64
  ordType : OrdType
  execInst : ExecInst
  price : BitVec 64
  triggerType : TriggerType
  triggerAction : TriggerAction
  triggerPrice : BitVec 64
  triggerPriceType : TriggerPriceType
  triggerPriceDirection : TriggerPriceDirection
  triggerTrailingDeltaBips : BitVec 64
  pegOffsetValue : BitVec 8
  pegPriceType : PegPriceType
  pegMoveType : BitVec 8
  pegOffsetType : PegOffsetType
  side : Side
  timeInForce : TimeInForce
  maxFloor : BitVec 64
  cashOrderQty : BitVec 64
  targetStrategy : BitVec 32
  strategyId : BitVec 64
  selfTradePreventionMode : SelfTradePreventionMode
  quoteNotionalLimit : BitVec 64
  cancelClOrdId : CancelClOrdId
  origClOrdId : OrigClOrdId
  clOrdId : ClOrdId
  symbol : Symbol
  deriving DecidableEq, Repr

namespace OrderCancelRequestAndNewOrderSingleMessage

def encode (message : OrderCancelRequestAndNewOrderSingleMessage) : List UInt8 :=
  encodeUInt 1 message.orderCancelRequestAndNewOrderSingleMode
    ++ (encodeUInt 1 message.orderRateLimitExceededMode
    ++ (encodeUIntLE 8 message.orderId
    ++ (encodeUInt 1 message.cancelRestrictions
    ++ (encodeUInt 1 message.priceExponent
    ++ (encodeUInt 1 message.qtyExponent
    ++ (encodeUIntLE 8 message.orderQtyOptional
    ++ (OrdType.encode message.ordType
    ++ (ExecInst.encode message.execInst
    ++ (encodeUIntLE 8 message.price
    ++ (TriggerType.encode message.triggerType
    ++ (TriggerAction.encode message.triggerAction
    ++ (encodeUIntLE 8 message.triggerPrice
    ++ (TriggerPriceType.encode message.triggerPriceType
    ++ (TriggerPriceDirection.encode message.triggerPriceDirection
    ++ (encodeUIntLE 8 message.triggerTrailingDeltaBips
    ++ (encodeUInt 1 message.pegOffsetValue
    ++ (PegPriceType.encode message.pegPriceType
    ++ (encodeUInt 1 message.pegMoveType
    ++ (PegOffsetType.encode message.pegOffsetType
    ++ (Side.encode message.side
    ++ (TimeInForce.encode message.timeInForce
    ++ (encodeUIntLE 8 message.maxFloor
    ++ (encodeUIntLE 8 message.cashOrderQty
    ++ (encodeUIntLE 4 message.targetStrategy
    ++ (encodeUIntLE 8 message.strategyId
    ++ (SelfTradePreventionMode.encode message.selfTradePreventionMode
    ++ (encodeUIntLE 8 message.quoteNotionalLimit
    ++ (CancelClOrdId.encode message.cancelClOrdId
    ++ (OrigClOrdId.encode message.origClOrdId
    ++ (ClOrdId.encode message.clOrdId
    ++ (Symbol.encode message.symbol)))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (OrderCancelRequestAndNewOrderSingleMessage × List UInt8) := do
  let (orderCancelRequestAndNewOrderSingleMode, bytes) ← decodeUInt 1 bytes
  let (orderRateLimitExceededMode, bytes) ← decodeUInt 1 bytes
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  let (cancelRestrictions, bytes) ← decodeUInt 1 bytes
  let (priceExponent, bytes) ← decodeUInt 1 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (orderQtyOptional, bytes) ← decodeUIntLE 8 bytes
  let (ordType, bytes) ← OrdType.decode bytes
  let (execInst, bytes) ← ExecInst.decode bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (triggerType, bytes) ← TriggerType.decode bytes
  let (triggerAction, bytes) ← TriggerAction.decode bytes
  let (triggerPrice, bytes) ← decodeUIntLE 8 bytes
  let (triggerPriceType, bytes) ← TriggerPriceType.decode bytes
  let (triggerPriceDirection, bytes) ← TriggerPriceDirection.decode bytes
  let (triggerTrailingDeltaBips, bytes) ← decodeUIntLE 8 bytes
  let (pegOffsetValue, bytes) ← decodeUInt 1 bytes
  let (pegPriceType, bytes) ← PegPriceType.decode bytes
  let (pegMoveType, bytes) ← decodeUInt 1 bytes
  let (pegOffsetType, bytes) ← PegOffsetType.decode bytes
  let (side, bytes) ← Side.decode bytes
  let (timeInForce, bytes) ← TimeInForce.decode bytes
  let (maxFloor, bytes) ← decodeUIntLE 8 bytes
  let (cashOrderQty, bytes) ← decodeUIntLE 8 bytes
  let (targetStrategy, bytes) ← decodeUIntLE 4 bytes
  let (strategyId, bytes) ← decodeUIntLE 8 bytes
  let (selfTradePreventionMode, bytes) ← SelfTradePreventionMode.decode bytes
  let (quoteNotionalLimit, bytes) ← decodeUIntLE 8 bytes
  let (cancelClOrdId, bytes) ← CancelClOrdId.decode bytes
  let (origClOrdId, bytes) ← OrigClOrdId.decode bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ orderCancelRequestAndNewOrderSingleMode, orderRateLimitExceededMode, orderId, cancelRestrictions, priceExponent, qtyExponent, orderQtyOptional, ordType, execInst, price, triggerType, triggerAction, triggerPrice, triggerPriceType, triggerPriceDirection, triggerTrailingDeltaBips, pegOffsetValue, pegPriceType, pegMoveType, pegOffsetType, side, timeInForce, maxFloor, cashOrderQty, targetStrategy, strategyId, selfTradePreventionMode, quoteNotionalLimit, cancelClOrdId, origClOrdId, clOrdId, symbol }, bytes)

theorem encode_length_pos (message : OrderCancelRequestAndNewOrderSingleMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OrderCancelRequestAndNewOrderSingleMessage) : (encode message).length ≤ 1118 := by
  have bound_cancelClOrdId := CancelClOrdId.encode_length_le message.cancelClOrdId
  have bound_origClOrdId := OrigClOrdId.encode_length_le message.origClOrdId
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length, OrdType.encode_length, ExecInst.encode_length, TriggerType.encode_length, TriggerAction.encode_length, TriggerPriceType.encode_length, TriggerPriceDirection.encode_length, PegPriceType.encode_length, PegOffsetType.encode_length, Side.encode_length, TimeInForce.encode_length, SelfTradePreventionMode.encode_length]
  omega

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : OrderCancelRequestAndNewOrderSingleMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrdType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ExecInst.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerAction.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerPriceType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerPriceDirection.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, PegPriceType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, PegOffsetType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Side.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TimeInForce.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, SelfTradePreventionMode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, CancelClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, OrigClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [Symbol.decode_encode, some_bind]
  rfl

end OrderCancelRequestAndNewOrderSingleMessage

/-- Sender Comp Id -/
structure SenderCompId where
  senderCompIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace SenderCompId

def encode (message : SenderCompId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.senderCompIdData.val.length)
    ++ (encodeMany Byte.encode message.senderCompIdData.val)

def decode (bytes : List UInt8) : Option (SenderCompId × List UInt8) := do
  let (senderCompIdLength, bytes) ← decodeUInt 1 bytes
  let (senderCompIdData_, bytes) ← decodeMany Byte.decode senderCompIdLength.toNat bytes
  if fits_senderCompIdData : senderCompIdData_.length < 256 ^ 1 then
    pure ({ senderCompIdData := ⟨senderCompIdData_, fits_senderCompIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : SenderCompId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SenderCompId) : (encode message).length ≤ 256 := by
  have bound_senderCompIdData := message.senderCompIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : SenderCompId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.senderCompIdData.length_lt]
  rfl

end SenderCompId

/-- Target Comp Id -/
structure TargetCompId where
  targetCompIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace TargetCompId

def encode (message : TargetCompId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.targetCompIdData.val.length)
    ++ (encodeMany Byte.encode message.targetCompIdData.val)

def decode (bytes : List UInt8) : Option (TargetCompId × List UInt8) := do
  let (targetCompIdLength, bytes) ← decodeUInt 1 bytes
  let (targetCompIdData_, bytes) ← decodeMany Byte.decode targetCompIdLength.toNat bytes
  if fits_targetCompIdData : targetCompIdData_.length < 256 ^ 1 then
    pure ({ targetCompIdData := ⟨targetCompIdData_, fits_targetCompIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : TargetCompId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : TargetCompId) : (encode message).length ≤ 256 := by
  have bound_targetCompIdData := message.targetCompIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : TargetCompId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.targetCompIdData.length_lt]
  rfl

end TargetCompId

/-- Raw Data -/
structure RawData where
  rawDataData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace RawData

def encode (message : RawData) : List UInt8 :=
  encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.rawDataData.val.length)
    ++ (encodeMany Byte.encode message.rawDataData.val)

def decode (bytes : List UInt8) : Option (RawData × List UInt8) := do
  let (rawDataLength, bytes) ← decodeUIntLE 2 bytes
  let (rawDataData_, bytes) ← decodeMany Byte.decode rawDataLength.toNat bytes
  if fits_rawDataData : rawDataData_.length < 256 ^ 2 then
    pure ({ rawDataData := ⟨rawDataData_, fits_rawDataData⟩ }, bytes)
  else none

theorem encode_length_pos (message : RawData) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : RawData) : (encode message).length ≤ 65537 := by
  have bound_rawDataData := message.rawDataData.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : RawData) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.rawDataData.length_lt]
  rfl

end RawData

/-- Username -/
structure Username where
  usernameData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace Username

def encode (message : Username) : List UInt8 :=
  encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.usernameData.val.length)
    ++ (encodeMany Byte.encode message.usernameData.val)

def decode (bytes : List UInt8) : Option (Username × List UInt8) := do
  let (usernameLength, bytes) ← decodeUIntLE 2 bytes
  let (usernameData_, bytes) ← decodeMany Byte.decode usernameLength.toNat bytes
  if fits_usernameData : usernameData_.length < 256 ^ 2 then
    pure ({ usernameData := ⟨usernameData_, fits_usernameData⟩ }, bytes)
  else none

theorem encode_length_pos (message : Username) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Username) : (encode message).length ≤ 65537 := by
  have bound_usernameData := message.usernameData.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : Username) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.usernameData.length_lt]
  rfl

end Username

/-- Logon Message -/
structure LogonMessage where
  encryptMethod : BitVec 8
  heartBtInt : BitVec 32
  resetSeqNumFlag : BitVec 8
  messageHandling : BitVec 8
  responseMode : BitVec 8
  executionReportType : BitVec 8
  dropCopyFlag : BitVec 8
  recvWindow : BitVec 32
  senderCompId : SenderCompId
  targetCompId : TargetCompId
  rawData : RawData
  username : Username
  deriving DecidableEq, Repr

namespace LogonMessage

def encode (message : LogonMessage) : List UInt8 :=
  encodeUInt 1 message.encryptMethod
    ++ (encodeUIntLE 4 message.heartBtInt
    ++ (encodeUInt 1 message.resetSeqNumFlag
    ++ (encodeUInt 1 message.messageHandling
    ++ (encodeUInt 1 message.responseMode
    ++ (encodeUInt 1 message.executionReportType
    ++ (encodeUInt 1 message.dropCopyFlag
    ++ (encodeUIntLE 4 message.recvWindow
    ++ (SenderCompId.encode message.senderCompId
    ++ (TargetCompId.encode message.targetCompId
    ++ (RawData.encode message.rawData
    ++ (Username.encode message.username)))))))))))

def decode (bytes : List UInt8) : Option (LogonMessage × List UInt8) := do
  let (encryptMethod, bytes) ← decodeUInt 1 bytes
  let (heartBtInt, bytes) ← decodeUIntLE 4 bytes
  let (resetSeqNumFlag, bytes) ← decodeUInt 1 bytes
  let (messageHandling, bytes) ← decodeUInt 1 bytes
  let (responseMode, bytes) ← decodeUInt 1 bytes
  let (executionReportType, bytes) ← decodeUInt 1 bytes
  let (dropCopyFlag, bytes) ← decodeUInt 1 bytes
  let (recvWindow, bytes) ← decodeUIntLE 4 bytes
  let (senderCompId, bytes) ← SenderCompId.decode bytes
  let (targetCompId, bytes) ← TargetCompId.decode bytes
  let (rawData, bytes) ← RawData.decode bytes
  let (username, bytes) ← Username.decode bytes
  pure ({ encryptMethod, heartBtInt, resetSeqNumFlag, messageHandling, responseMode, executionReportType, dropCopyFlag, recvWindow, senderCompId, targetCompId, rawData, username }, bytes)

theorem encode_length_pos (message : LogonMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : LogonMessage) : (encode message).length ≤ 131600 := by
  have bound_senderCompId := SenderCompId.encode_length_le message.senderCompId
  have bound_targetCompId := TargetCompId.encode_length_le message.targetCompId
  have bound_rawData := RawData.encode_length_le message.rawData
  have bound_username := Username.encode_length_le message.username
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : LogonMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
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
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, SenderCompId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TargetCompId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, RawData.decode_encode, some_bind]
  dsimp only
  rw [Username.decode_encode, some_bind]
  rfl

end LogonMessage

/-- Uuid -/
structure Uuid where
  uuidData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace Uuid

def encode (message : Uuid) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.uuidData.val.length)
    ++ (encodeMany Byte.encode message.uuidData.val)

def decode (bytes : List UInt8) : Option (Uuid × List UInt8) := do
  let (uuidLength, bytes) ← decodeUInt 1 bytes
  let (uuidData_, bytes) ← decodeMany Byte.decode uuidLength.toNat bytes
  if fits_uuidData : uuidData_.length < 256 ^ 1 then
    pure ({ uuidData := ⟨uuidData_, fits_uuidData⟩ }, bytes)
  else none

theorem encode_length_pos (message : Uuid) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Uuid) : (encode message).length ≤ 256 := by
  have bound_uuidData := message.uuidData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : Uuid) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.uuidData.length_lt]
  rfl

end Uuid

/-- Logon Ack Message -/
structure LogonAckMessage where
  encryptMethod : BitVec 8
  heartBtInt : BitVec 32
  sbeSchemaIdVersionDeprecated : BitVec 8
  uuid : Uuid
  deriving DecidableEq, Repr

namespace LogonAckMessage

def encode (message : LogonAckMessage) : List UInt8 :=
  encodeUInt 1 message.encryptMethod
    ++ (encodeUIntLE 4 message.heartBtInt
    ++ (encodeUInt 1 message.sbeSchemaIdVersionDeprecated
    ++ (Uuid.encode message.uuid)))

def decode (bytes : List UInt8) : Option (LogonAckMessage × List UInt8) := do
  let (encryptMethod, bytes) ← decodeUInt 1 bytes
  let (heartBtInt, bytes) ← decodeUIntLE 4 bytes
  let (sbeSchemaIdVersionDeprecated, bytes) ← decodeUInt 1 bytes
  let (uuid, bytes) ← Uuid.decode bytes
  pure ({ encryptMethod, heartBtInt, sbeSchemaIdVersionDeprecated, uuid }, bytes)

theorem encode_length_pos (message : LogonAckMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : LogonAckMessage) : (encode message).length ≤ 262 := by
  have bound_uuid := Uuid.encode_length_le message.uuid
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : LogonAckMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Uuid.decode_encode, some_bind]
  rfl

end LogonAckMessage

/-- New Order Single Message -/
structure NewOrderSingleMessage where
  priceExponent : BitVec 8
  qtyExponent : BitVec 8
  orderQtyOptional : BitVec 64
  ordType : OrdType
  execInst : ExecInst
  price : BitVec 64
  triggerType : TriggerType
  triggerAction : TriggerAction
  triggerPrice : BitVec 64
  triggerPriceType : TriggerPriceType
  triggerPriceDirection : TriggerPriceDirection
  triggerTrailingDeltaBips : BitVec 64
  pegOffsetValue : BitVec 8
  pegPriceType : PegPriceType
  pegMoveType : BitVec 8
  pegOffsetType : PegOffsetType
  side : Side
  timeInForce : TimeInForce
  maxFloor : BitVec 64
  cashOrderQty : BitVec 64
  targetStrategy : BitVec 32
  strategyId : BitVec 64
  selfTradePreventionMode : SelfTradePreventionMode
  sor : BitVec 8
  quoteNotionalLimit : BitVec 64
  clOrdId : ClOrdId
  symbol : Symbol
  deriving DecidableEq, Repr

namespace NewOrderSingleMessage

def encode (message : NewOrderSingleMessage) : List UInt8 :=
  encodeUInt 1 message.priceExponent
    ++ (encodeUInt 1 message.qtyExponent
    ++ (encodeUIntLE 8 message.orderQtyOptional
    ++ (OrdType.encode message.ordType
    ++ (ExecInst.encode message.execInst
    ++ (encodeUIntLE 8 message.price
    ++ (TriggerType.encode message.triggerType
    ++ (TriggerAction.encode message.triggerAction
    ++ (encodeUIntLE 8 message.triggerPrice
    ++ (TriggerPriceType.encode message.triggerPriceType
    ++ (TriggerPriceDirection.encode message.triggerPriceDirection
    ++ (encodeUIntLE 8 message.triggerTrailingDeltaBips
    ++ (encodeUInt 1 message.pegOffsetValue
    ++ (PegPriceType.encode message.pegPriceType
    ++ (encodeUInt 1 message.pegMoveType
    ++ (PegOffsetType.encode message.pegOffsetType
    ++ (Side.encode message.side
    ++ (TimeInForce.encode message.timeInForce
    ++ (encodeUIntLE 8 message.maxFloor
    ++ (encodeUIntLE 8 message.cashOrderQty
    ++ (encodeUIntLE 4 message.targetStrategy
    ++ (encodeUIntLE 8 message.strategyId
    ++ (SelfTradePreventionMode.encode message.selfTradePreventionMode
    ++ (encodeUInt 1 message.sor
    ++ (encodeUIntLE 8 message.quoteNotionalLimit
    ++ (ClOrdId.encode message.clOrdId
    ++ (Symbol.encode message.symbol))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (NewOrderSingleMessage × List UInt8) := do
  let (priceExponent, bytes) ← decodeUInt 1 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (orderQtyOptional, bytes) ← decodeUIntLE 8 bytes
  let (ordType, bytes) ← OrdType.decode bytes
  let (execInst, bytes) ← ExecInst.decode bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (triggerType, bytes) ← TriggerType.decode bytes
  let (triggerAction, bytes) ← TriggerAction.decode bytes
  let (triggerPrice, bytes) ← decodeUIntLE 8 bytes
  let (triggerPriceType, bytes) ← TriggerPriceType.decode bytes
  let (triggerPriceDirection, bytes) ← TriggerPriceDirection.decode bytes
  let (triggerTrailingDeltaBips, bytes) ← decodeUIntLE 8 bytes
  let (pegOffsetValue, bytes) ← decodeUInt 1 bytes
  let (pegPriceType, bytes) ← PegPriceType.decode bytes
  let (pegMoveType, bytes) ← decodeUInt 1 bytes
  let (pegOffsetType, bytes) ← PegOffsetType.decode bytes
  let (side, bytes) ← Side.decode bytes
  let (timeInForce, bytes) ← TimeInForce.decode bytes
  let (maxFloor, bytes) ← decodeUIntLE 8 bytes
  let (cashOrderQty, bytes) ← decodeUIntLE 8 bytes
  let (targetStrategy, bytes) ← decodeUIntLE 4 bytes
  let (strategyId, bytes) ← decodeUIntLE 8 bytes
  let (selfTradePreventionMode, bytes) ← SelfTradePreventionMode.decode bytes
  let (sor, bytes) ← decodeUInt 1 bytes
  let (quoteNotionalLimit, bytes) ← decodeUIntLE 8 bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ priceExponent, qtyExponent, orderQtyOptional, ordType, execInst, price, triggerType, triggerAction, triggerPrice, triggerPriceType, triggerPriceDirection, triggerTrailingDeltaBips, pegOffsetValue, pegPriceType, pegMoveType, pegOffsetType, side, timeInForce, maxFloor, cashOrderQty, targetStrategy, strategyId, selfTradePreventionMode, sor, quoteNotionalLimit, clOrdId, symbol }, bytes)

theorem encode_length_pos (message : NewOrderSingleMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : NewOrderSingleMessage) : (encode message).length ≤ 596 := by
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length, OrdType.encode_length, ExecInst.encode_length, TriggerType.encode_length, TriggerAction.encode_length, TriggerPriceType.encode_length, TriggerPriceDirection.encode_length, PegPriceType.encode_length, PegOffsetType.encode_length, Side.encode_length, TimeInForce.encode_length, SelfTradePreventionMode.encode_length]
  omega

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : NewOrderSingleMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrdType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ExecInst.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerAction.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerPriceType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerPriceDirection.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, PegPriceType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, PegOffsetType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Side.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TimeInForce.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, SelfTradePreventionMode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [Symbol.decode_encode, some_bind]
  rfl

end NewOrderSingleMessage

/-- New Order List Message List Triggering Instructions Group: 3 bytes -/
structure NewOrderListMessageListTriggeringInstructionsGroup where
  listTriggerType : ListTriggerType
  listTriggerTriggerIndex : BitVec 8
  listTriggerAction : ListTriggerAction
  deriving DecidableEq, Repr

namespace NewOrderListMessageListTriggeringInstructionsGroup

def encode (message : NewOrderListMessageListTriggeringInstructionsGroup) : List UInt8 :=
  ListTriggerType.encode message.listTriggerType
    ++ (encodeUInt 1 message.listTriggerTriggerIndex
    ++ (ListTriggerAction.encode message.listTriggerAction))

def decode (bytes : List UInt8) : Option (NewOrderListMessageListTriggeringInstructionsGroup × List UInt8) := do
  let (listTriggerType, bytes) ← ListTriggerType.decode bytes
  let (listTriggerTriggerIndex, bytes) ← decodeUInt 1 bytes
  let (listTriggerAction, bytes) ← ListTriggerAction.decode bytes
  pure ({ listTriggerType, listTriggerTriggerIndex, listTriggerAction }, bytes)

@[simp] theorem encode_length (message : NewOrderListMessageListTriggeringInstructionsGroup) : (encode message).length = 3 := by
  unfold encode
  simp only [List.length_append, ListTriggerType.encode_length, encodeUInt_length, ListTriggerAction.encode_length]

theorem encode_length_pos (message : NewOrderListMessageListTriggeringInstructionsGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : NewOrderListMessageListTriggeringInstructionsGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, ListTriggerType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [ListTriggerAction.decode_encode, some_bind]
  rfl

end NewOrderListMessageListTriggeringInstructionsGroup

/-- New Order List Message List Triggering Instructions Groups -/
structure NewOrderListMessageListTriggeringInstructionsGroups where
  blockLengthUint8 : BitVec 8
  newOrderListMessageListTriggeringInstructionsGroup : Bounded 1 NewOrderListMessageListTriggeringInstructionsGroup
  deriving DecidableEq, Repr

namespace NewOrderListMessageListTriggeringInstructionsGroups

def encode (message : NewOrderListMessageListTriggeringInstructionsGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.newOrderListMessageListTriggeringInstructionsGroup.val.length)
    ++ (encodeMany NewOrderListMessageListTriggeringInstructionsGroup.encode message.newOrderListMessageListTriggeringInstructionsGroup.val))

def decode (bytes : List UInt8) : Option (NewOrderListMessageListTriggeringInstructionsGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint8, bytes) ← decodeUInt 1 bytes
  let (newOrderListMessageListTriggeringInstructionsGroup_, bytes) ← decodeMany NewOrderListMessageListTriggeringInstructionsGroup.decode numInGroupUint8.toNat bytes
  if fits_newOrderListMessageListTriggeringInstructionsGroup : newOrderListMessageListTriggeringInstructionsGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, newOrderListMessageListTriggeringInstructionsGroup := ⟨newOrderListMessageListTriggeringInstructionsGroup_, fits_newOrderListMessageListTriggeringInstructionsGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : NewOrderListMessageListTriggeringInstructionsGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : NewOrderListMessageListTriggeringInstructionsGroups) : (encode message).length ≤ 767 := by
  have bound_newOrderListMessageListTriggeringInstructionsGroup := message.newOrderListMessageListTriggeringInstructionsGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const NewOrderListMessageListTriggeringInstructionsGroup.encode 3 NewOrderListMessageListTriggeringInstructionsGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : NewOrderListMessageListTriggeringInstructionsGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 NewOrderListMessageListTriggeringInstructionsGroup.encode NewOrderListMessageListTriggeringInstructionsGroup.decode NewOrderListMessageListTriggeringInstructionsGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.newOrderListMessageListTriggeringInstructionsGroup.length_lt]
  rfl

end NewOrderListMessageListTriggeringInstructionsGroups

/-- New Order List Message Orders Group -/
structure NewOrderListMessageOrdersGroup where
  priceExponent : BitVec 8
  qtyExponent : BitVec 8
  orderQtyOptional : BitVec 64
  ordType : OrdType
  execInst : ExecInst
  price : BitVec 64
  triggerType : TriggerType
  triggerAction : TriggerAction
  triggerPrice : BitVec 64
  triggerPriceType : TriggerPriceType
  triggerPriceDirection : TriggerPriceDirection
  triggerTrailingDeltaBips : BitVec 64
  pegOffsetValue : BitVec 8
  pegPriceType : PegPriceType
  pegMoveType : BitVec 8
  pegOffsetType : PegOffsetType
  side : Side
  timeInForce : TimeInForce
  maxFloor : BitVec 64
  cashOrderQty : BitVec 64
  targetStrategy : BitVec 32
  strategyId : BitVec 64
  selfTradePreventionMode : SelfTradePreventionMode
  quoteNotionalLimit : BitVec 64
  newOrderListMessageListTriggeringInstructionsGroups : NewOrderListMessageListTriggeringInstructionsGroups
  clOrdId : ClOrdId
  symbol : Symbol
  deriving DecidableEq, Repr

namespace NewOrderListMessageOrdersGroup

def encode (message : NewOrderListMessageOrdersGroup) : List UInt8 :=
  encodeUInt 1 message.priceExponent
    ++ (encodeUInt 1 message.qtyExponent
    ++ (encodeUIntLE 8 message.orderQtyOptional
    ++ (OrdType.encode message.ordType
    ++ (ExecInst.encode message.execInst
    ++ (encodeUIntLE 8 message.price
    ++ (TriggerType.encode message.triggerType
    ++ (TriggerAction.encode message.triggerAction
    ++ (encodeUIntLE 8 message.triggerPrice
    ++ (TriggerPriceType.encode message.triggerPriceType
    ++ (TriggerPriceDirection.encode message.triggerPriceDirection
    ++ (encodeUIntLE 8 message.triggerTrailingDeltaBips
    ++ (encodeUInt 1 message.pegOffsetValue
    ++ (PegPriceType.encode message.pegPriceType
    ++ (encodeUInt 1 message.pegMoveType
    ++ (PegOffsetType.encode message.pegOffsetType
    ++ (Side.encode message.side
    ++ (TimeInForce.encode message.timeInForce
    ++ (encodeUIntLE 8 message.maxFloor
    ++ (encodeUIntLE 8 message.cashOrderQty
    ++ (encodeUIntLE 4 message.targetStrategy
    ++ (encodeUIntLE 8 message.strategyId
    ++ (SelfTradePreventionMode.encode message.selfTradePreventionMode
    ++ (encodeUIntLE 8 message.quoteNotionalLimit
    ++ (NewOrderListMessageListTriggeringInstructionsGroups.encode message.newOrderListMessageListTriggeringInstructionsGroups
    ++ (ClOrdId.encode message.clOrdId
    ++ (Symbol.encode message.symbol))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (NewOrderListMessageOrdersGroup × List UInt8) := do
  let (priceExponent, bytes) ← decodeUInt 1 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (orderQtyOptional, bytes) ← decodeUIntLE 8 bytes
  let (ordType, bytes) ← OrdType.decode bytes
  let (execInst, bytes) ← ExecInst.decode bytes
  let (price, bytes) ← decodeUIntLE 8 bytes
  let (triggerType, bytes) ← TriggerType.decode bytes
  let (triggerAction, bytes) ← TriggerAction.decode bytes
  let (triggerPrice, bytes) ← decodeUIntLE 8 bytes
  let (triggerPriceType, bytes) ← TriggerPriceType.decode bytes
  let (triggerPriceDirection, bytes) ← TriggerPriceDirection.decode bytes
  let (triggerTrailingDeltaBips, bytes) ← decodeUIntLE 8 bytes
  let (pegOffsetValue, bytes) ← decodeUInt 1 bytes
  let (pegPriceType, bytes) ← PegPriceType.decode bytes
  let (pegMoveType, bytes) ← decodeUInt 1 bytes
  let (pegOffsetType, bytes) ← PegOffsetType.decode bytes
  let (side, bytes) ← Side.decode bytes
  let (timeInForce, bytes) ← TimeInForce.decode bytes
  let (maxFloor, bytes) ← decodeUIntLE 8 bytes
  let (cashOrderQty, bytes) ← decodeUIntLE 8 bytes
  let (targetStrategy, bytes) ← decodeUIntLE 4 bytes
  let (strategyId, bytes) ← decodeUIntLE 8 bytes
  let (selfTradePreventionMode, bytes) ← SelfTradePreventionMode.decode bytes
  let (quoteNotionalLimit, bytes) ← decodeUIntLE 8 bytes
  let (newOrderListMessageListTriggeringInstructionsGroups, bytes) ← NewOrderListMessageListTriggeringInstructionsGroups.decode bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ priceExponent, qtyExponent, orderQtyOptional, ordType, execInst, price, triggerType, triggerAction, triggerPrice, triggerPriceType, triggerPriceDirection, triggerTrailingDeltaBips, pegOffsetValue, pegPriceType, pegMoveType, pegOffsetType, side, timeInForce, maxFloor, cashOrderQty, targetStrategy, strategyId, selfTradePreventionMode, quoteNotionalLimit, newOrderListMessageListTriggeringInstructionsGroups, clOrdId, symbol }, bytes)

theorem encode_length_pos (message : NewOrderListMessageOrdersGroup) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : NewOrderListMessageOrdersGroup) : (encode message).length ≤ 1362 := by
  have bound_newOrderListMessageListTriggeringInstructionsGroups := NewOrderListMessageListTriggeringInstructionsGroups.encode_length_le message.newOrderListMessageListTriggeringInstructionsGroups
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length, OrdType.encode_length, ExecInst.encode_length, TriggerType.encode_length, TriggerAction.encode_length, TriggerPriceType.encode_length, TriggerPriceDirection.encode_length, PegPriceType.encode_length, PegOffsetType.encode_length, Side.encode_length, TimeInForce.encode_length, SelfTradePreventionMode.encode_length]
  omega

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : NewOrderListMessageOrdersGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, OrdType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ExecInst.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerAction.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerPriceType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TriggerPriceDirection.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, PegPriceType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, PegOffsetType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Side.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TimeInForce.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, SelfTradePreventionMode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, NewOrderListMessageListTriggeringInstructionsGroups.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [Symbol.decode_encode, some_bind]
  rfl

end NewOrderListMessageOrdersGroup

/-- New Order List Message Orders Groups -/
structure NewOrderListMessageOrdersGroups where
  blockLengthUint16 : BitVec 16
  newOrderListMessageOrdersGroup : Bounded 1 NewOrderListMessageOrdersGroup
  deriving DecidableEq, Repr

namespace NewOrderListMessageOrdersGroups

def encode (message : NewOrderListMessageOrdersGroups) : List UInt8 :=
  encodeUIntLE 2 message.blockLengthUint16
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.newOrderListMessageOrdersGroup.val.length)
    ++ (encodeMany NewOrderListMessageOrdersGroup.encode message.newOrderListMessageOrdersGroup.val))

def decode (bytes : List UInt8) : Option (NewOrderListMessageOrdersGroups × List UInt8) := do
  let (blockLengthUint16, bytes) ← decodeUIntLE 2 bytes
  let (numInGroupUint8, bytes) ← decodeUInt 1 bytes
  let (newOrderListMessageOrdersGroup_, bytes) ← decodeMany NewOrderListMessageOrdersGroup.decode numInGroupUint8.toNat bytes
  if fits_newOrderListMessageOrdersGroup : newOrderListMessageOrdersGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint16, newOrderListMessageOrdersGroup := ⟨newOrderListMessageOrdersGroup_, fits_newOrderListMessageOrdersGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : NewOrderListMessageOrdersGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : NewOrderListMessageOrdersGroups) : (encode message).length ≤ 347313 := by
  have bound_newOrderListMessageOrdersGroup := message.newOrderListMessageOrdersGroup.length_lt
  have bound_newOrderListMessageOrdersGroup_items := encodeMany_length_le NewOrderListMessageOrdersGroup.encode 1362 NewOrderListMessageOrdersGroup.encode_length_le message.newOrderListMessageOrdersGroup.val
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : NewOrderListMessageOrdersGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 NewOrderListMessageOrdersGroup.encode NewOrderListMessageOrdersGroup.decode NewOrderListMessageOrdersGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.newOrderListMessageOrdersGroup.length_lt]
  rfl

end NewOrderListMessageOrdersGroups

/-- Cl List Id -/
structure ClListId where
  clListIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace ClListId

def encode (message : ClListId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.clListIdData.val.length)
    ++ (encodeMany Byte.encode message.clListIdData.val)

def decode (bytes : List UInt8) : Option (ClListId × List UInt8) := do
  let (clListIdLength, bytes) ← decodeUInt 1 bytes
  let (clListIdData_, bytes) ← decodeMany Byte.decode clListIdLength.toNat bytes
  if fits_clListIdData : clListIdData_.length < 256 ^ 1 then
    pure ({ clListIdData := ⟨clListIdData_, fits_clListIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : ClListId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ClListId) : (encode message).length ≤ 256 := by
  have bound_clListIdData := message.clListIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : ClListId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.clListIdData.length_lt]
  rfl

end ClListId

/-- New Order List Message -/
structure NewOrderListMessage where
  contingencyType : BitVec 8
  opo : BitVec 8
  newOrderListMessageOrdersGroups : NewOrderListMessageOrdersGroups
  clListId : ClListId
  deriving DecidableEq, Repr

namespace NewOrderListMessage

def encode (message : NewOrderListMessage) : List UInt8 :=
  encodeUInt 1 message.contingencyType
    ++ (encodeUInt 1 message.opo
    ++ (NewOrderListMessageOrdersGroups.encode message.newOrderListMessageOrdersGroups
    ++ (ClListId.encode message.clListId)))

def decode (bytes : List UInt8) : Option (NewOrderListMessage × List UInt8) := do
  let (contingencyType, bytes) ← decodeUInt 1 bytes
  let (opo, bytes) ← decodeUInt 1 bytes
  let (newOrderListMessageOrdersGroups, bytes) ← NewOrderListMessageOrdersGroups.decode bytes
  let (clListId, bytes) ← ClListId.decode bytes
  pure ({ contingencyType, opo, newOrderListMessageOrdersGroups, clListId }, bytes)

theorem encode_length_pos (message : NewOrderListMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : NewOrderListMessage) : (encode message).length ≤ 347571 := by
  have bound_newOrderListMessageOrdersGroups := NewOrderListMessageOrdersGroups.encode_length_le message.newOrderListMessageOrdersGroups
  have bound_clListId := ClListId.encode_length_le message.clListId
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : NewOrderListMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, NewOrderListMessageOrdersGroups.decode_encode, some_bind]
  dsimp only
  rw [ClListId.decode_encode, some_bind]
  rfl

end NewOrderListMessage

/-- Order Cancel Request Message -/
structure OrderCancelRequestMessage where
  orderId : BitVec 64
  listId : BitVec 64
  cancelRestrictions : BitVec 8
  clOrdId : ClOrdId
  origClOrdId : OrigClOrdId
  origClListId : OrigClListId
  symbol : Symbol
  deriving DecidableEq, Repr

namespace OrderCancelRequestMessage

def encode (message : OrderCancelRequestMessage) : List UInt8 :=
  encodeUIntLE 8 message.orderId
    ++ (encodeUIntLE 8 message.listId
    ++ (encodeUInt 1 message.cancelRestrictions
    ++ (ClOrdId.encode message.clOrdId
    ++ (OrigClOrdId.encode message.origClOrdId
    ++ (OrigClListId.encode message.origClListId
    ++ (Symbol.encode message.symbol))))))

def decode (bytes : List UInt8) : Option (OrderCancelRequestMessage × List UInt8) := do
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  let (listId, bytes) ← decodeUIntLE 8 bytes
  let (cancelRestrictions, bytes) ← decodeUInt 1 bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (origClOrdId, bytes) ← OrigClOrdId.decode bytes
  let (origClListId, bytes) ← OrigClListId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ orderId, listId, cancelRestrictions, clOrdId, origClOrdId, origClListId, symbol }, bytes)

theorem encode_length_pos (message : OrderCancelRequestMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OrderCancelRequestMessage) : (encode message).length ≤ 1041 := by
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_origClOrdId := OrigClOrdId.encode_length_le message.origClOrdId
  have bound_origClListId := OrigClListId.encode_length_le message.origClListId
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : OrderCancelRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, OrigClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, OrigClListId.decode_encode, some_bind]
  dsimp only
  rw [Symbol.decode_encode, some_bind]
  rfl

end OrderCancelRequestMessage

/-- List Status Message List Triggering Instructions Group: 3 bytes -/
structure ListStatusMessageListTriggeringInstructionsGroup where
  listTriggerType : ListTriggerType
  listTriggerTriggerIndex : BitVec 8
  listTriggerAction : ListTriggerAction
  deriving DecidableEq, Repr

namespace ListStatusMessageListTriggeringInstructionsGroup

def encode (message : ListStatusMessageListTriggeringInstructionsGroup) : List UInt8 :=
  ListTriggerType.encode message.listTriggerType
    ++ (encodeUInt 1 message.listTriggerTriggerIndex
    ++ (ListTriggerAction.encode message.listTriggerAction))

def decode (bytes : List UInt8) : Option (ListStatusMessageListTriggeringInstructionsGroup × List UInt8) := do
  let (listTriggerType, bytes) ← ListTriggerType.decode bytes
  let (listTriggerTriggerIndex, bytes) ← decodeUInt 1 bytes
  let (listTriggerAction, bytes) ← ListTriggerAction.decode bytes
  pure ({ listTriggerType, listTriggerTriggerIndex, listTriggerAction }, bytes)

@[simp] theorem encode_length (message : ListStatusMessageListTriggeringInstructionsGroup) : (encode message).length = 3 := by
  unfold encode
  simp only [List.length_append, ListTriggerType.encode_length, encodeUInt_length, ListTriggerAction.encode_length]

theorem encode_length_pos (message : ListStatusMessageListTriggeringInstructionsGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ListStatusMessageListTriggeringInstructionsGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, ListTriggerType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [ListTriggerAction.decode_encode, some_bind]
  rfl

end ListStatusMessageListTriggeringInstructionsGroup

/-- List Status Message List Triggering Instructions Groups -/
structure ListStatusMessageListTriggeringInstructionsGroups where
  blockLengthUint8 : BitVec 8
  listStatusMessageListTriggeringInstructionsGroup : Bounded 1 ListStatusMessageListTriggeringInstructionsGroup
  deriving DecidableEq, Repr

namespace ListStatusMessageListTriggeringInstructionsGroups

def encode (message : ListStatusMessageListTriggeringInstructionsGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.listStatusMessageListTriggeringInstructionsGroup.val.length)
    ++ (encodeMany ListStatusMessageListTriggeringInstructionsGroup.encode message.listStatusMessageListTriggeringInstructionsGroup.val))

def decode (bytes : List UInt8) : Option (ListStatusMessageListTriggeringInstructionsGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint8, bytes) ← decodeUInt 1 bytes
  let (listStatusMessageListTriggeringInstructionsGroup_, bytes) ← decodeMany ListStatusMessageListTriggeringInstructionsGroup.decode numInGroupUint8.toNat bytes
  if fits_listStatusMessageListTriggeringInstructionsGroup : listStatusMessageListTriggeringInstructionsGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, listStatusMessageListTriggeringInstructionsGroup := ⟨listStatusMessageListTriggeringInstructionsGroup_, fits_listStatusMessageListTriggeringInstructionsGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : ListStatusMessageListTriggeringInstructionsGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ListStatusMessageListTriggeringInstructionsGroups) : (encode message).length ≤ 767 := by
  have bound_listStatusMessageListTriggeringInstructionsGroup := message.listStatusMessageListTriggeringInstructionsGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const ListStatusMessageListTriggeringInstructionsGroup.encode 3 ListStatusMessageListTriggeringInstructionsGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : ListStatusMessageListTriggeringInstructionsGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 ListStatusMessageListTriggeringInstructionsGroup.encode ListStatusMessageListTriggeringInstructionsGroup.decode ListStatusMessageListTriggeringInstructionsGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.listStatusMessageListTriggeringInstructionsGroup.length_lt]
  rfl

end ListStatusMessageListTriggeringInstructionsGroups

/-- List Status Message Orders Group -/
structure ListStatusMessageOrdersGroup where
  orderId : BitVec 64
  ordRejReason : BitVec 8
  errorCodeOptional : BitVec 32
  listStatusMessageListTriggeringInstructionsGroups : ListStatusMessageListTriggeringInstructionsGroups
  clOrdId : ClOrdId
  symbol : Symbol
  errorText : ErrorText
  deriving DecidableEq, Repr

namespace ListStatusMessageOrdersGroup

def encode (message : ListStatusMessageOrdersGroup) : List UInt8 :=
  encodeUIntLE 8 message.orderId
    ++ (encodeUInt 1 message.ordRejReason
    ++ (encodeUIntLE 4 message.errorCodeOptional
    ++ (ListStatusMessageListTriggeringInstructionsGroups.encode message.listStatusMessageListTriggeringInstructionsGroups
    ++ (ClOrdId.encode message.clOrdId
    ++ (Symbol.encode message.symbol
    ++ (ErrorText.encode message.errorText))))))

def decode (bytes : List UInt8) : Option (ListStatusMessageOrdersGroup × List UInt8) := do
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  let (ordRejReason, bytes) ← decodeUInt 1 bytes
  let (errorCodeOptional, bytes) ← decodeUIntLE 4 bytes
  let (listStatusMessageListTriggeringInstructionsGroups, bytes) ← ListStatusMessageListTriggeringInstructionsGroups.decode bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  let (errorText, bytes) ← ErrorText.decode bytes
  pure ({ orderId, ordRejReason, errorCodeOptional, listStatusMessageListTriggeringInstructionsGroups, clOrdId, symbol, errorText }, bytes)

theorem encode_length_pos (message : ListStatusMessageOrdersGroup) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ListStatusMessageOrdersGroup) : (encode message).length ≤ 66829 := by
  have bound_listStatusMessageListTriggeringInstructionsGroups := ListStatusMessageListTriggeringInstructionsGroups.encode_length_le message.listStatusMessageListTriggeringInstructionsGroups
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_symbol := Symbol.encode_length_le message.symbol
  have bound_errorText := ErrorText.encode_length_le message.errorText
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : ListStatusMessageOrdersGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, ListStatusMessageListTriggeringInstructionsGroups.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Symbol.decode_encode, some_bind]
  dsimp only
  rw [ErrorText.decode_encode, some_bind]
  rfl

end ListStatusMessageOrdersGroup

/-- List Status Message Orders Groups -/
structure ListStatusMessageOrdersGroups where
  blockLengthUint8 : BitVec 8
  listStatusMessageOrdersGroup : Bounded 1 ListStatusMessageOrdersGroup
  deriving DecidableEq, Repr

namespace ListStatusMessageOrdersGroups

def encode (message : ListStatusMessageOrdersGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.listStatusMessageOrdersGroup.val.length)
    ++ (encodeMany ListStatusMessageOrdersGroup.encode message.listStatusMessageOrdersGroup.val))

def decode (bytes : List UInt8) : Option (ListStatusMessageOrdersGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint8, bytes) ← decodeUInt 1 bytes
  let (listStatusMessageOrdersGroup_, bytes) ← decodeMany ListStatusMessageOrdersGroup.decode numInGroupUint8.toNat bytes
  if fits_listStatusMessageOrdersGroup : listStatusMessageOrdersGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, listStatusMessageOrdersGroup := ⟨listStatusMessageOrdersGroup_, fits_listStatusMessageOrdersGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : ListStatusMessageOrdersGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ListStatusMessageOrdersGroups) : (encode message).length ≤ 17041397 := by
  have bound_listStatusMessageOrdersGroup := message.listStatusMessageOrdersGroup.length_lt
  have bound_listStatusMessageOrdersGroup_items := encodeMany_length_le ListStatusMessageOrdersGroup.encode 66829 ListStatusMessageOrdersGroup.encode_length_le message.listStatusMessageOrdersGroup.val
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : ListStatusMessageOrdersGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 ListStatusMessageOrdersGroup.encode ListStatusMessageOrdersGroup.decode ListStatusMessageOrdersGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.listStatusMessageOrdersGroup.length_lt]
  rfl

end ListStatusMessageOrdersGroups

/-- List Status Message -/
structure ListStatusMessage where
  listId : BitVec 64
  contingencyTypeOptional : BitVec 8
  listStatusType : BitVec 8
  listOrderStatus : BitVec 8
  listRejectReason : BitVec 8
  transactTimeOptional : BitVec 64
  listStatusMessageOrdersGroups : ListStatusMessageOrdersGroups
  clListId : ClListId
  origClListId : OrigClListId
  deriving DecidableEq, Repr

namespace ListStatusMessage

def encode (message : ListStatusMessage) : List UInt8 :=
  encodeUIntLE 8 message.listId
    ++ (encodeUInt 1 message.contingencyTypeOptional
    ++ (encodeUInt 1 message.listStatusType
    ++ (encodeUInt 1 message.listOrderStatus
    ++ (encodeUInt 1 message.listRejectReason
    ++ (encodeUIntLE 8 message.transactTimeOptional
    ++ (ListStatusMessageOrdersGroups.encode message.listStatusMessageOrdersGroups
    ++ (ClListId.encode message.clListId
    ++ (OrigClListId.encode message.origClListId))))))))

def decode (bytes : List UInt8) : Option (ListStatusMessage × List UInt8) := do
  let (listId, bytes) ← decodeUIntLE 8 bytes
  let (contingencyTypeOptional, bytes) ← decodeUInt 1 bytes
  let (listStatusType, bytes) ← decodeUInt 1 bytes
  let (listOrderStatus, bytes) ← decodeUInt 1 bytes
  let (listRejectReason, bytes) ← decodeUInt 1 bytes
  let (transactTimeOptional, bytes) ← decodeUIntLE 8 bytes
  let (listStatusMessageOrdersGroups, bytes) ← ListStatusMessageOrdersGroups.decode bytes
  let (clListId, bytes) ← ClListId.decode bytes
  let (origClListId, bytes) ← OrigClListId.decode bytes
  pure ({ listId, contingencyTypeOptional, listStatusType, listOrderStatus, listRejectReason, transactTimeOptional, listStatusMessageOrdersGroups, clListId, origClListId }, bytes)

theorem encode_length_pos (message : ListStatusMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ListStatusMessage) : (encode message).length ≤ 17041929 := by
  have bound_listStatusMessageOrdersGroups := ListStatusMessageOrdersGroups.encode_length_le message.listStatusMessageOrdersGroups
  have bound_clListId := ClListId.encode_length_le message.clListId
  have bound_origClListId := OrigClListId.encode_length_le message.origClListId
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : ListStatusMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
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
  rw [List.append_assoc, ListStatusMessageOrdersGroups.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ClListId.decode_encode, some_bind]
  dsimp only
  rw [OrigClListId.decode_encode, some_bind]
  rfl

end ListStatusMessage

/-- Order Mass Cancel Request Message -/
structure OrderMassCancelRequestMessage where
  massCancelRequestType : MassCancelRequestType
  symbol : Symbol
  clOrdId : ClOrdId
  deriving DecidableEq, Repr

namespace OrderMassCancelRequestMessage

def encode (message : OrderMassCancelRequestMessage) : List UInt8 :=
  MassCancelRequestType.encode message.massCancelRequestType
    ++ (Symbol.encode message.symbol
    ++ (ClOrdId.encode message.clOrdId))

def decode (bytes : List UInt8) : Option (OrderMassCancelRequestMessage × List UInt8) := do
  let (massCancelRequestType, bytes) ← MassCancelRequestType.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  pure ({ massCancelRequestType, symbol, clOrdId }, bytes)

theorem encode_length_pos (message : OrderMassCancelRequestMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [MassCancelRequestType.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OrderMassCancelRequestMessage) : (encode message).length ≤ 513 := by
  have bound_symbol := Symbol.encode_length_le message.symbol
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, MassCancelRequestType.encode_length]
  omega

@[simp] theorem decode_encode (message : OrderMassCancelRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MassCancelRequestType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Symbol.decode_encode, some_bind]
  dsimp only
  rw [ClOrdId.decode_encode, some_bind]
  rfl

end OrderMassCancelRequestMessage

/-- Order Mass Cancel Report Message -/
structure OrderMassCancelReportMessage where
  massCancelRequestType : MassCancelRequestType
  massCancelResponse : MassCancelResponse
  massCancelRejectReason : BitVec 8
  totalAffectedOrders : BitVec 64
  errorCodeOptional : BitVec 32
  symbol : Symbol
  clOrdId : ClOrdId
  errorText : ErrorText
  deriving DecidableEq, Repr

namespace OrderMassCancelReportMessage

def encode (message : OrderMassCancelReportMessage) : List UInt8 :=
  MassCancelRequestType.encode message.massCancelRequestType
    ++ (MassCancelResponse.encode message.massCancelResponse
    ++ (encodeUInt 1 message.massCancelRejectReason
    ++ (encodeUIntLE 8 message.totalAffectedOrders
    ++ (encodeUIntLE 4 message.errorCodeOptional
    ++ (Symbol.encode message.symbol
    ++ (ClOrdId.encode message.clOrdId
    ++ (ErrorText.encode message.errorText)))))))

def decode (bytes : List UInt8) : Option (OrderMassCancelReportMessage × List UInt8) := do
  let (massCancelRequestType, bytes) ← MassCancelRequestType.decode bytes
  let (massCancelResponse, bytes) ← MassCancelResponse.decode bytes
  let (massCancelRejectReason, bytes) ← decodeUInt 1 bytes
  let (totalAffectedOrders, bytes) ← decodeUIntLE 8 bytes
  let (errorCodeOptional, bytes) ← decodeUIntLE 4 bytes
  let (symbol, bytes) ← Symbol.decode bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (errorText, bytes) ← ErrorText.decode bytes
  pure ({ massCancelRequestType, massCancelResponse, massCancelRejectReason, totalAffectedOrders, errorCodeOptional, symbol, clOrdId, errorText }, bytes)

theorem encode_length_pos (message : OrderMassCancelReportMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [MassCancelRequestType.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OrderMassCancelReportMessage) : (encode message).length ≤ 66064 := by
  have bound_symbol := Symbol.encode_length_le message.symbol
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_errorText := ErrorText.encode_length_le message.errorText
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, MassCancelRequestType.encode_length, MassCancelResponse.encode_length, encodeUInt_length, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : OrderMassCancelReportMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MassCancelRequestType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, MassCancelResponse.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Symbol.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [ErrorText.decode_encode, some_bind]
  rfl

end OrderMassCancelReportMessage

/-- Order Amend Keep Priority Request Message -/
structure OrderAmendKeepPriorityRequestMessage where
  orderId : BitVec 64
  qtyExponent : BitVec 8
  orderQty : BitVec 64
  clOrdId : ClOrdId
  origClOrdId : OrigClOrdId
  symbol : Symbol
  deriving DecidableEq, Repr

namespace OrderAmendKeepPriorityRequestMessage

def encode (message : OrderAmendKeepPriorityRequestMessage) : List UInt8 :=
  encodeUIntLE 8 message.orderId
    ++ (encodeUInt 1 message.qtyExponent
    ++ (encodeUIntLE 8 message.orderQty
    ++ (ClOrdId.encode message.clOrdId
    ++ (OrigClOrdId.encode message.origClOrdId
    ++ (Symbol.encode message.symbol)))))

def decode (bytes : List UInt8) : Option (OrderAmendKeepPriorityRequestMessage × List UInt8) := do
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (orderQty, bytes) ← decodeUIntLE 8 bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (origClOrdId, bytes) ← OrigClOrdId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ orderId, qtyExponent, orderQty, clOrdId, origClOrdId, symbol }, bytes)

theorem encode_length_pos (message : OrderAmendKeepPriorityRequestMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OrderAmendKeepPriorityRequestMessage) : (encode message).length ≤ 785 := by
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_origClOrdId := OrigClOrdId.encode_length_le message.origClOrdId
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : OrderAmendKeepPriorityRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, OrigClOrdId.decode_encode, some_bind]
  dsimp only
  rw [Symbol.decode_encode, some_bind]
  rfl

end OrderAmendKeepPriorityRequestMessage

/-- Order Amend Reject Message -/
structure OrderAmendRejectMessage where
  orderId : BitVec 64
  qtyExponent : BitVec 8
  orderQty : BitVec 64
  errorCode : BitVec 32
  clOrdId : ClOrdId
  origClOrdId : OrigClOrdId
  symbol : Symbol
  errorText : ErrorText
  deriving DecidableEq, Repr

namespace OrderAmendRejectMessage

def encode (message : OrderAmendRejectMessage) : List UInt8 :=
  encodeUIntLE 8 message.orderId
    ++ (encodeUInt 1 message.qtyExponent
    ++ (encodeUIntLE 8 message.orderQty
    ++ (encodeUIntLE 4 message.errorCode
    ++ (ClOrdId.encode message.clOrdId
    ++ (OrigClOrdId.encode message.origClOrdId
    ++ (Symbol.encode message.symbol
    ++ (ErrorText.encode message.errorText)))))))

def decode (bytes : List UInt8) : Option (OrderAmendRejectMessage × List UInt8) := do
  let (orderId, bytes) ← decodeUIntLE 8 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (orderQty, bytes) ← decodeUIntLE 8 bytes
  let (errorCode, bytes) ← decodeUIntLE 4 bytes
  let (clOrdId, bytes) ← ClOrdId.decode bytes
  let (origClOrdId, bytes) ← OrigClOrdId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  let (errorText, bytes) ← ErrorText.decode bytes
  pure ({ orderId, qtyExponent, orderQty, errorCode, clOrdId, origClOrdId, symbol, errorText }, bytes)

theorem encode_length_pos (message : OrderAmendRejectMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OrderAmendRejectMessage) : (encode message).length ≤ 66326 := by
  have bound_clOrdId := ClOrdId.encode_length_le message.clOrdId
  have bound_origClOrdId := OrigClOrdId.encode_length_le message.origClOrdId
  have bound_symbol := Symbol.encode_length_le message.symbol
  have bound_errorText := ErrorText.encode_length_le message.errorText
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : OrderAmendRejectMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, ClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, OrigClOrdId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Symbol.decode_encode, some_bind]
  dsimp only
  rw [ErrorText.decode_encode, some_bind]
  rfl

end OrderAmendRejectMessage

/-- Req Id -/
structure ReqId where
  reqIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace ReqId

def encode (message : ReqId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.reqIdData.val.length)
    ++ (encodeMany Byte.encode message.reqIdData.val)

def decode (bytes : List UInt8) : Option (ReqId × List UInt8) := do
  let (reqIdLength, bytes) ← decodeUInt 1 bytes
  let (reqIdData_, bytes) ← decodeMany Byte.decode reqIdLength.toNat bytes
  if fits_reqIdData : reqIdData_.length < 256 ^ 1 then
    pure ({ reqIdData := ⟨reqIdData_, fits_reqIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : ReqId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ReqId) : (encode message).length ≤ 256 := by
  have bound_reqIdData := message.reqIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : ReqId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.reqIdData.length_lt]
  rfl

end ReqId

/-- Limit Query Message -/
structure LimitQueryMessage where
  reqId : ReqId
  deriving DecidableEq, Repr

namespace LimitQueryMessage

def encode (message : LimitQueryMessage) : List UInt8 :=
  ReqId.encode message.reqId

def decode (bytes : List UInt8) : Option (LimitQueryMessage × List UInt8) := do
  let (reqId, bytes) ← ReqId.decode bytes
  pure ({ reqId }, bytes)

theorem encode_length_pos (message : LimitQueryMessage) : (encode message).length > 0 := by
  have positive := ReqId.encode_length_pos message.reqId
  unfold encode
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : LimitQueryMessage) : (encode message).length ≤ 256 := by
  have bound_reqId := ReqId.encode_length_le message.reqId
  unfold encode
  omega

@[simp] theorem decode_encode (message : LimitQueryMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [ReqId.decode_encode, some_bind]
  rfl

end LimitQueryMessage

/-- Limit Response Message Limit Indicators Group: 22 bytes -/
structure LimitResponseMessageLimitIndicatorsGroup where
  limitType : LimitType
  limitCount : BitVec 64
  limitMax : BitVec 64
  limitResetInterval : BitVec 32
  limitResetIntervalResolution : LimitResetIntervalResolution
  deriving DecidableEq, Repr

namespace LimitResponseMessageLimitIndicatorsGroup

def encode (message : LimitResponseMessageLimitIndicatorsGroup) : List UInt8 :=
  LimitType.encode message.limitType
    ++ (encodeUIntLE 8 message.limitCount
    ++ (encodeUIntLE 8 message.limitMax
    ++ (encodeUIntLE 4 message.limitResetInterval
    ++ (LimitResetIntervalResolution.encode message.limitResetIntervalResolution))))

def decode (bytes : List UInt8) : Option (LimitResponseMessageLimitIndicatorsGroup × List UInt8) := do
  let (limitType, bytes) ← LimitType.decode bytes
  let (limitCount, bytes) ← decodeUIntLE 8 bytes
  let (limitMax, bytes) ← decodeUIntLE 8 bytes
  let (limitResetInterval, bytes) ← decodeUIntLE 4 bytes
  let (limitResetIntervalResolution, bytes) ← LimitResetIntervalResolution.decode bytes
  pure ({ limitType, limitCount, limitMax, limitResetInterval, limitResetIntervalResolution }, bytes)

@[simp] theorem encode_length (message : LimitResponseMessageLimitIndicatorsGroup) : (encode message).length = 22 := by
  unfold encode
  simp only [List.length_append, LimitType.encode_length, encodeUIntLE_length, LimitResetIntervalResolution.encode_length]

theorem encode_length_pos (message : LimitResponseMessageLimitIndicatorsGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : LimitResponseMessageLimitIndicatorsGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, LimitType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [LimitResetIntervalResolution.decode_encode, some_bind]
  rfl

end LimitResponseMessageLimitIndicatorsGroup

/-- Limit Response Message Limit Indicators Groups -/
structure LimitResponseMessageLimitIndicatorsGroups where
  blockLengthUint8 : BitVec 8
  limitResponseMessageLimitIndicatorsGroup : Bounded 1 LimitResponseMessageLimitIndicatorsGroup
  deriving DecidableEq, Repr

namespace LimitResponseMessageLimitIndicatorsGroups

def encode (message : LimitResponseMessageLimitIndicatorsGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.limitResponseMessageLimitIndicatorsGroup.val.length)
    ++ (encodeMany LimitResponseMessageLimitIndicatorsGroup.encode message.limitResponseMessageLimitIndicatorsGroup.val))

def decode (bytes : List UInt8) : Option (LimitResponseMessageLimitIndicatorsGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint8, bytes) ← decodeUInt 1 bytes
  let (limitResponseMessageLimitIndicatorsGroup_, bytes) ← decodeMany LimitResponseMessageLimitIndicatorsGroup.decode numInGroupUint8.toNat bytes
  if fits_limitResponseMessageLimitIndicatorsGroup : limitResponseMessageLimitIndicatorsGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, limitResponseMessageLimitIndicatorsGroup := ⟨limitResponseMessageLimitIndicatorsGroup_, fits_limitResponseMessageLimitIndicatorsGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : LimitResponseMessageLimitIndicatorsGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : LimitResponseMessageLimitIndicatorsGroups) : (encode message).length ≤ 5612 := by
  have bound_limitResponseMessageLimitIndicatorsGroup := message.limitResponseMessageLimitIndicatorsGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const LimitResponseMessageLimitIndicatorsGroup.encode 22 LimitResponseMessageLimitIndicatorsGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : LimitResponseMessageLimitIndicatorsGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 LimitResponseMessageLimitIndicatorsGroup.encode LimitResponseMessageLimitIndicatorsGroup.decode LimitResponseMessageLimitIndicatorsGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.limitResponseMessageLimitIndicatorsGroup.length_lt]
  rfl

end LimitResponseMessageLimitIndicatorsGroups

/-- Limit Response Message -/
structure LimitResponseMessage where
  limitResponseMessageLimitIndicatorsGroups : LimitResponseMessageLimitIndicatorsGroups
  reqId : ReqId
  deriving DecidableEq, Repr

namespace LimitResponseMessage

def encode (message : LimitResponseMessage) : List UInt8 :=
  LimitResponseMessageLimitIndicatorsGroups.encode message.limitResponseMessageLimitIndicatorsGroups
    ++ (ReqId.encode message.reqId)

def decode (bytes : List UInt8) : Option (LimitResponseMessage × List UInt8) := do
  let (limitResponseMessageLimitIndicatorsGroups, bytes) ← LimitResponseMessageLimitIndicatorsGroups.decode bytes
  let (reqId, bytes) ← ReqId.decode bytes
  pure ({ limitResponseMessageLimitIndicatorsGroups, reqId }, bytes)

theorem encode_length_pos (message : LimitResponseMessage) : (encode message).length > 0 := by
  have positive := LimitResponseMessageLimitIndicatorsGroups.encode_length_pos message.limitResponseMessageLimitIndicatorsGroups
  unfold encode
  simp only [List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : LimitResponseMessage) : (encode message).length ≤ 5868 := by
  have bound_limitResponseMessageLimitIndicatorsGroups := LimitResponseMessageLimitIndicatorsGroups.encode_length_le message.limitResponseMessageLimitIndicatorsGroups
  have bound_reqId := ReqId.encode_length_le message.reqId
  unfold encode
  simp only [List.length_append]
  omega

@[simp] theorem decode_encode (message : LimitResponseMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, LimitResponseMessageLimitIndicatorsGroups.decode_encode, some_bind]
  dsimp only
  rw [ReqId.decode_encode, some_bind]
  rfl

end LimitResponseMessage

/-- Instrument Req Id -/
structure InstrumentReqId where
  instrumentReqIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace InstrumentReqId

def encode (message : InstrumentReqId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.instrumentReqIdData.val.length)
    ++ (encodeMany Byte.encode message.instrumentReqIdData.val)

def decode (bytes : List UInt8) : Option (InstrumentReqId × List UInt8) := do
  let (instrumentReqIdLength, bytes) ← decodeUInt 1 bytes
  let (instrumentReqIdData_, bytes) ← decodeMany Byte.decode instrumentReqIdLength.toNat bytes
  if fits_instrumentReqIdData : instrumentReqIdData_.length < 256 ^ 1 then
    pure ({ instrumentReqIdData := ⟨instrumentReqIdData_, fits_instrumentReqIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : InstrumentReqId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : InstrumentReqId) : (encode message).length ≤ 256 := by
  have bound_instrumentReqIdData := message.instrumentReqIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : InstrumentReqId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.instrumentReqIdData.length_lt]
  rfl

end InstrumentReqId

/-- Instrument List Request Message -/
structure InstrumentListRequestMessage where
  instrumentListRequestType : BitVec 8
  instrumentReqId : InstrumentReqId
  symbol : Symbol
  deriving DecidableEq, Repr

namespace InstrumentListRequestMessage

def encode (message : InstrumentListRequestMessage) : List UInt8 :=
  encodeUInt 1 message.instrumentListRequestType
    ++ (InstrumentReqId.encode message.instrumentReqId
    ++ (Symbol.encode message.symbol))

def decode (bytes : List UInt8) : Option (InstrumentListRequestMessage × List UInt8) := do
  let (instrumentListRequestType, bytes) ← decodeUInt 1 bytes
  let (instrumentReqId, bytes) ← InstrumentReqId.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ instrumentListRequestType, instrumentReqId, symbol }, bytes)

theorem encode_length_pos (message : InstrumentListRequestMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : InstrumentListRequestMessage) : (encode message).length ≤ 513 := by
  have bound_instrumentReqId := InstrumentReqId.encode_length_le message.instrumentReqId
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : InstrumentListRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, InstrumentReqId.decode_encode, some_bind]
  dsimp only
  rw [Symbol.decode_encode, some_bind]
  rfl

end InstrumentListRequestMessage

/-- Currency -/
structure Currency where
  currencyData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace Currency

def encode (message : Currency) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.currencyData.val.length)
    ++ (encodeMany Byte.encode message.currencyData.val)

def decode (bytes : List UInt8) : Option (Currency × List UInt8) := do
  let (currencyLength, bytes) ← decodeUInt 1 bytes
  let (currencyData_, bytes) ← decodeMany Byte.decode currencyLength.toNat bytes
  if fits_currencyData : currencyData_.length < 256 ^ 1 then
    pure ({ currencyData := ⟨currencyData_, fits_currencyData⟩ }, bytes)
  else none

theorem encode_length_pos (message : Currency) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Currency) : (encode message).length ≤ 256 := by
  have bound_currencyData := message.currencyData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : Currency) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.currencyData.length_lt]
  rfl

end Currency

/-- Instrument List Message Related Sym Group -/
structure InstrumentListMessageRelatedSymGroup where
  priceExponent : BitVec 8
  qtyExponent : BitVec 8
  minTradeVol : BitVec 64
  maxTradeVol : BitVec 64
  minQtyIncrement : BitVec 64
  marketMinTradeVol : BitVec 64
  marketMaxTradeVol : BitVec 64
  marketMinQtyIncrement : BitVec 64
  startPriceRange : BitVec 64
  endPriceRange : BitVec 64
  minPriceIncrement : BitVec 64
  symbol : Symbol
  currency : Currency
  deriving DecidableEq, Repr

namespace InstrumentListMessageRelatedSymGroup

def encode (message : InstrumentListMessageRelatedSymGroup) : List UInt8 :=
  encodeUInt 1 message.priceExponent
    ++ (encodeUInt 1 message.qtyExponent
    ++ (encodeUIntLE 8 message.minTradeVol
    ++ (encodeUIntLE 8 message.maxTradeVol
    ++ (encodeUIntLE 8 message.minQtyIncrement
    ++ (encodeUIntLE 8 message.marketMinTradeVol
    ++ (encodeUIntLE 8 message.marketMaxTradeVol
    ++ (encodeUIntLE 8 message.marketMinQtyIncrement
    ++ (encodeUIntLE 8 message.startPriceRange
    ++ (encodeUIntLE 8 message.endPriceRange
    ++ (encodeUIntLE 8 message.minPriceIncrement
    ++ (Symbol.encode message.symbol
    ++ (Currency.encode message.currency))))))))))))

def decode (bytes : List UInt8) : Option (InstrumentListMessageRelatedSymGroup × List UInt8) := do
  let (priceExponent, bytes) ← decodeUInt 1 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (minTradeVol, bytes) ← decodeUIntLE 8 bytes
  let (maxTradeVol, bytes) ← decodeUIntLE 8 bytes
  let (minQtyIncrement, bytes) ← decodeUIntLE 8 bytes
  let (marketMinTradeVol, bytes) ← decodeUIntLE 8 bytes
  let (marketMaxTradeVol, bytes) ← decodeUIntLE 8 bytes
  let (marketMinQtyIncrement, bytes) ← decodeUIntLE 8 bytes
  let (startPriceRange, bytes) ← decodeUIntLE 8 bytes
  let (endPriceRange, bytes) ← decodeUIntLE 8 bytes
  let (minPriceIncrement, bytes) ← decodeUIntLE 8 bytes
  let (symbol, bytes) ← Symbol.decode bytes
  let (currency, bytes) ← Currency.decode bytes
  pure ({ priceExponent, qtyExponent, minTradeVol, maxTradeVol, minQtyIncrement, marketMinTradeVol, marketMaxTradeVol, marketMinQtyIncrement, startPriceRange, endPriceRange, minPriceIncrement, symbol, currency }, bytes)

theorem encode_length_pos (message : InstrumentListMessageRelatedSymGroup) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : InstrumentListMessageRelatedSymGroup) : (encode message).length ≤ 586 := by
  have bound_symbol := Symbol.encode_length_le message.symbol
  have bound_currency := Currency.encode_length_le message.currency
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : InstrumentListMessageRelatedSymGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Symbol.decode_encode, some_bind]
  dsimp only
  rw [Currency.decode_encode, some_bind]
  rfl

end InstrumentListMessageRelatedSymGroup

/-- Instrument List Message Related Sym Groups -/
structure InstrumentListMessageRelatedSymGroups where
  blockLengthUint16 : BitVec 16
  instrumentListMessageRelatedSymGroup : Bounded 2 InstrumentListMessageRelatedSymGroup
  deriving DecidableEq, Repr

namespace InstrumentListMessageRelatedSymGroups

def encode (message : InstrumentListMessageRelatedSymGroups) : List UInt8 :=
  encodeUIntLE 2 message.blockLengthUint16
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.instrumentListMessageRelatedSymGroup.val.length)
    ++ (encodeMany InstrumentListMessageRelatedSymGroup.encode message.instrumentListMessageRelatedSymGroup.val))

def decode (bytes : List UInt8) : Option (InstrumentListMessageRelatedSymGroups × List UInt8) := do
  let (blockLengthUint16, bytes) ← decodeUIntLE 2 bytes
  let (numInGroupUint16, bytes) ← decodeUIntLE 2 bytes
  let (instrumentListMessageRelatedSymGroup_, bytes) ← decodeMany InstrumentListMessageRelatedSymGroup.decode numInGroupUint16.toNat bytes
  if fits_instrumentListMessageRelatedSymGroup : instrumentListMessageRelatedSymGroup_.length < 256 ^ 2 then
    pure ({ blockLengthUint16, instrumentListMessageRelatedSymGroup := ⟨instrumentListMessageRelatedSymGroup_, fits_instrumentListMessageRelatedSymGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : InstrumentListMessageRelatedSymGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : InstrumentListMessageRelatedSymGroups) : (encode message).length ≤ 38403514 := by
  have bound_instrumentListMessageRelatedSymGroup := message.instrumentListMessageRelatedSymGroup.length_lt
  have bound_instrumentListMessageRelatedSymGroup_items := encodeMany_length_le InstrumentListMessageRelatedSymGroup.encode 586 InstrumentListMessageRelatedSymGroup.encode_length_le message.instrumentListMessageRelatedSymGroup.val
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : InstrumentListMessageRelatedSymGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 InstrumentListMessageRelatedSymGroup.encode InstrumentListMessageRelatedSymGroup.decode InstrumentListMessageRelatedSymGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.instrumentListMessageRelatedSymGroup.length_lt]
  rfl

end InstrumentListMessageRelatedSymGroups

/-- Instrument List Message -/
structure InstrumentListMessage where
  instrumentListMessageRelatedSymGroups : InstrumentListMessageRelatedSymGroups
  instrumentReqId : InstrumentReqId
  deriving DecidableEq, Repr

namespace InstrumentListMessage

def encode (message : InstrumentListMessage) : List UInt8 :=
  InstrumentListMessageRelatedSymGroups.encode message.instrumentListMessageRelatedSymGroups
    ++ (InstrumentReqId.encode message.instrumentReqId)

def decode (bytes : List UInt8) : Option (InstrumentListMessage × List UInt8) := do
  let (instrumentListMessageRelatedSymGroups, bytes) ← InstrumentListMessageRelatedSymGroups.decode bytes
  let (instrumentReqId, bytes) ← InstrumentReqId.decode bytes
  pure ({ instrumentListMessageRelatedSymGroups, instrumentReqId }, bytes)

theorem encode_length_pos (message : InstrumentListMessage) : (encode message).length > 0 := by
  have positive := InstrumentListMessageRelatedSymGroups.encode_length_pos message.instrumentListMessageRelatedSymGroups
  unfold encode
  simp only [List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : InstrumentListMessage) : (encode message).length ≤ 38403770 := by
  have bound_instrumentListMessageRelatedSymGroups := InstrumentListMessageRelatedSymGroups.encode_length_le message.instrumentListMessageRelatedSymGroups
  have bound_instrumentReqId := InstrumentReqId.encode_length_le message.instrumentReqId
  unfold encode
  simp only [List.length_append]
  omega

@[simp] theorem decode_encode (message : InstrumentListMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, InstrumentListMessageRelatedSymGroups.decode_encode, some_bind]
  dsimp only
  rw [InstrumentReqId.decode_encode, some_bind]
  rfl

end InstrumentListMessage

/-- Market Data Request Message Related Sym Group -/
structure MarketDataRequestMessageRelatedSymGroup where
  symbol : Symbol
  deriving DecidableEq, Repr

namespace MarketDataRequestMessageRelatedSymGroup

def encode (message : MarketDataRequestMessageRelatedSymGroup) : List UInt8 :=
  Symbol.encode message.symbol

def decode (bytes : List UInt8) : Option (MarketDataRequestMessageRelatedSymGroup × List UInt8) := do
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ symbol }, bytes)

theorem encode_length_pos (message : MarketDataRequestMessageRelatedSymGroup) : (encode message).length > 0 := by
  have positive := Symbol.encode_length_pos message.symbol
  unfold encode
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataRequestMessageRelatedSymGroup) : (encode message).length ≤ 256 := by
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  omega

@[simp] theorem decode_encode (message : MarketDataRequestMessageRelatedSymGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [Symbol.decode_encode, some_bind]
  rfl

end MarketDataRequestMessageRelatedSymGroup

/-- Market Data Request Message Related Sym Groups -/
structure MarketDataRequestMessageRelatedSymGroups where
  blockLengthUint16 : BitVec 16
  marketDataRequestMessageRelatedSymGroup : Bounded 2 MarketDataRequestMessageRelatedSymGroup
  deriving DecidableEq, Repr

namespace MarketDataRequestMessageRelatedSymGroups

def encode (message : MarketDataRequestMessageRelatedSymGroups) : List UInt8 :=
  encodeUIntLE 2 message.blockLengthUint16
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.marketDataRequestMessageRelatedSymGroup.val.length)
    ++ (encodeMany MarketDataRequestMessageRelatedSymGroup.encode message.marketDataRequestMessageRelatedSymGroup.val))

def decode (bytes : List UInt8) : Option (MarketDataRequestMessageRelatedSymGroups × List UInt8) := do
  let (blockLengthUint16, bytes) ← decodeUIntLE 2 bytes
  let (numInGroupUint16, bytes) ← decodeUIntLE 2 bytes
  let (marketDataRequestMessageRelatedSymGroup_, bytes) ← decodeMany MarketDataRequestMessageRelatedSymGroup.decode numInGroupUint16.toNat bytes
  if fits_marketDataRequestMessageRelatedSymGroup : marketDataRequestMessageRelatedSymGroup_.length < 256 ^ 2 then
    pure ({ blockLengthUint16, marketDataRequestMessageRelatedSymGroup := ⟨marketDataRequestMessageRelatedSymGroup_, fits_marketDataRequestMessageRelatedSymGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataRequestMessageRelatedSymGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataRequestMessageRelatedSymGroups) : (encode message).length ≤ 16776964 := by
  have bound_marketDataRequestMessageRelatedSymGroup := message.marketDataRequestMessageRelatedSymGroup.length_lt
  have bound_marketDataRequestMessageRelatedSymGroup_items := encodeMany_length_le MarketDataRequestMessageRelatedSymGroup.encode 256 MarketDataRequestMessageRelatedSymGroup.encode_length_le message.marketDataRequestMessageRelatedSymGroup.val
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : MarketDataRequestMessageRelatedSymGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 MarketDataRequestMessageRelatedSymGroup.encode MarketDataRequestMessageRelatedSymGroup.decode MarketDataRequestMessageRelatedSymGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataRequestMessageRelatedSymGroup.length_lt]
  rfl

end MarketDataRequestMessageRelatedSymGroups

/-- Market Data Request Message M D Entry Types Group: 1 bytes -/
structure MarketDataRequestMessageMDEntryTypesGroup where
  mdEntryType : MdEntryType
  deriving DecidableEq, Repr

namespace MarketDataRequestMessageMDEntryTypesGroup

def encode (message : MarketDataRequestMessageMDEntryTypesGroup) : List UInt8 :=
  MdEntryType.encode message.mdEntryType

def decode (bytes : List UInt8) : Option (MarketDataRequestMessageMDEntryTypesGroup × List UInt8) := do
  let (mdEntryType, bytes) ← MdEntryType.decode bytes
  pure ({ mdEntryType }, bytes)

@[simp] theorem encode_length (message : MarketDataRequestMessageMDEntryTypesGroup) : (encode message).length = 1 := by
  unfold encode
  simp only [MdEntryType.encode_length]

theorem encode_length_pos (message : MarketDataRequestMessageMDEntryTypesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataRequestMessageMDEntryTypesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [MdEntryType.decode_encode, some_bind]
  rfl

end MarketDataRequestMessageMDEntryTypesGroup

/-- Market Data Request Message M D Entry Types Groups -/
structure MarketDataRequestMessageMDEntryTypesGroups where
  blockLengthUint8 : BitVec 8
  marketDataRequestMessageMDEntryTypesGroup : Bounded 1 MarketDataRequestMessageMDEntryTypesGroup
  deriving DecidableEq, Repr

namespace MarketDataRequestMessageMDEntryTypesGroups

def encode (message : MarketDataRequestMessageMDEntryTypesGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.marketDataRequestMessageMDEntryTypesGroup.val.length)
    ++ (encodeMany MarketDataRequestMessageMDEntryTypesGroup.encode message.marketDataRequestMessageMDEntryTypesGroup.val))

def decode (bytes : List UInt8) : Option (MarketDataRequestMessageMDEntryTypesGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint8, bytes) ← decodeUInt 1 bytes
  let (marketDataRequestMessageMDEntryTypesGroup_, bytes) ← decodeMany MarketDataRequestMessageMDEntryTypesGroup.decode numInGroupUint8.toNat bytes
  if fits_marketDataRequestMessageMDEntryTypesGroup : marketDataRequestMessageMDEntryTypesGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, marketDataRequestMessageMDEntryTypesGroup := ⟨marketDataRequestMessageMDEntryTypesGroup_, fits_marketDataRequestMessageMDEntryTypesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataRequestMessageMDEntryTypesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataRequestMessageMDEntryTypesGroups) : (encode message).length ≤ 257 := by
  have bound_marketDataRequestMessageMDEntryTypesGroup := message.marketDataRequestMessageMDEntryTypesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const MarketDataRequestMessageMDEntryTypesGroup.encode 1 MarketDataRequestMessageMDEntryTypesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataRequestMessageMDEntryTypesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 MarketDataRequestMessageMDEntryTypesGroup.encode MarketDataRequestMessageMDEntryTypesGroup.decode MarketDataRequestMessageMDEntryTypesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataRequestMessageMDEntryTypesGroup.length_lt]
  rfl

end MarketDataRequestMessageMDEntryTypesGroups

/-- Md Req Id -/
structure MdReqId where
  mdReqIdData : Bounded 1 UInt8
  deriving DecidableEq, Repr

namespace MdReqId

def encode (message : MdReqId) : List UInt8 :=
  encodeUInt 1 (BitVec.ofNat (8 * 1) message.mdReqIdData.val.length)
    ++ (encodeMany Byte.encode message.mdReqIdData.val)

def decode (bytes : List UInt8) : Option (MdReqId × List UInt8) := do
  let (mdReqIdLength, bytes) ← decodeUInt 1 bytes
  let (mdReqIdData_, bytes) ← decodeMany Byte.decode mdReqIdLength.toNat bytes
  if fits_mdReqIdData : mdReqIdData_.length < 256 ^ 1 then
    pure ({ mdReqIdData := ⟨mdReqIdData_, fits_mdReqIdData⟩ }, bytes)
  else none

theorem encode_length_pos (message : MdReqId) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MdReqId) : (encode message).length ≤ 256 := by
  have bound_mdReqIdData := message.mdReqIdData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : MdReqId) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.mdReqIdData.length_lt]
  rfl

end MdReqId

/-- Market Data Request Message -/
structure MarketDataRequestMessage where
  subscriptionRequestType : SubscriptionRequestType
  marketDepth : BitVec 16
  aggregatedBook : BitVec 8
  marketDataRequestMessageRelatedSymGroups : MarketDataRequestMessageRelatedSymGroups
  marketDataRequestMessageMDEntryTypesGroups : MarketDataRequestMessageMDEntryTypesGroups
  mdReqId : MdReqId
  deriving DecidableEq, Repr

namespace MarketDataRequestMessage

def encode (message : MarketDataRequestMessage) : List UInt8 :=
  SubscriptionRequestType.encode message.subscriptionRequestType
    ++ (encodeUIntLE 2 message.marketDepth
    ++ (encodeUInt 1 message.aggregatedBook
    ++ (MarketDataRequestMessageRelatedSymGroups.encode message.marketDataRequestMessageRelatedSymGroups
    ++ (MarketDataRequestMessageMDEntryTypesGroups.encode message.marketDataRequestMessageMDEntryTypesGroups
    ++ (MdReqId.encode message.mdReqId)))))

def decode (bytes : List UInt8) : Option (MarketDataRequestMessage × List UInt8) := do
  let (subscriptionRequestType, bytes) ← SubscriptionRequestType.decode bytes
  let (marketDepth, bytes) ← decodeUIntLE 2 bytes
  let (aggregatedBook, bytes) ← decodeUInt 1 bytes
  let (marketDataRequestMessageRelatedSymGroups, bytes) ← MarketDataRequestMessageRelatedSymGroups.decode bytes
  let (marketDataRequestMessageMDEntryTypesGroups, bytes) ← MarketDataRequestMessageMDEntryTypesGroups.decode bytes
  let (mdReqId, bytes) ← MdReqId.decode bytes
  pure ({ subscriptionRequestType, marketDepth, aggregatedBook, marketDataRequestMessageRelatedSymGroups, marketDataRequestMessageMDEntryTypesGroups, mdReqId }, bytes)

theorem encode_length_pos (message : MarketDataRequestMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [SubscriptionRequestType.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataRequestMessage) : (encode message).length ≤ 16777481 := by
  have bound_marketDataRequestMessageRelatedSymGroups := MarketDataRequestMessageRelatedSymGroups.encode_length_le message.marketDataRequestMessageRelatedSymGroups
  have bound_marketDataRequestMessageMDEntryTypesGroups := MarketDataRequestMessageMDEntryTypesGroups.encode_length_le message.marketDataRequestMessageMDEntryTypesGroups
  have bound_mdReqId := MdReqId.encode_length_le message.mdReqId
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, SubscriptionRequestType.encode_length, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketDataRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, SubscriptionRequestType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, MarketDataRequestMessageRelatedSymGroups.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, MarketDataRequestMessageMDEntryTypesGroups.decode_encode, some_bind]
  dsimp only
  rw [MdReqId.decode_encode, some_bind]
  rfl

end MarketDataRequestMessage

/-- Market Data Request Reject Message -/
structure MarketDataRequestRejectMessage where
  mdReqRejReason : MdReqRejReason
  errorCodeOptional : BitVec 32
  mdReqId : MdReqId
  text : Text
  deriving DecidableEq, Repr

namespace MarketDataRequestRejectMessage

def encode (message : MarketDataRequestRejectMessage) : List UInt8 :=
  MdReqRejReason.encode message.mdReqRejReason
    ++ (encodeUIntLE 4 message.errorCodeOptional
    ++ (MdReqId.encode message.mdReqId
    ++ (Text.encode message.text)))

def decode (bytes : List UInt8) : Option (MarketDataRequestRejectMessage × List UInt8) := do
  let (mdReqRejReason, bytes) ← MdReqRejReason.decode bytes
  let (errorCodeOptional, bytes) ← decodeUIntLE 4 bytes
  let (mdReqId, bytes) ← MdReqId.decode bytes
  let (text, bytes) ← Text.decode bytes
  pure ({ mdReqRejReason, errorCodeOptional, mdReqId, text }, bytes)

theorem encode_length_pos (message : MarketDataRequestRejectMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [MdReqRejReason.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataRequestRejectMessage) : (encode message).length ≤ 65798 := by
  have bound_mdReqId := MdReqId.encode_length_le message.mdReqId
  have bound_text := Text.encode_length_le message.text
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, MdReqRejReason.encode_length, encodeUIntLE_length]
  omega

@[simp] theorem decode_encode (message : MarketDataRequestRejectMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MdReqRejReason.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, MdReqId.decode_encode, some_bind]
  dsimp only
  rw [Text.decode_encode, some_bind]
  rfl

end MarketDataRequestRejectMessage

/-- Market Data Snapshot Message M D Entries Bids Group: 16 bytes -/
structure MarketDataSnapshotMessageMDEntriesBidsGroup where
  mdEntryPx : BitVec 64
  mdEntrySize : BitVec 64
  deriving DecidableEq, Repr

namespace MarketDataSnapshotMessageMDEntriesBidsGroup

def encode (message : MarketDataSnapshotMessageMDEntriesBidsGroup) : List UInt8 :=
  encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySize)

def decode (bytes : List UInt8) : Option (MarketDataSnapshotMessageMDEntriesBidsGroup × List UInt8) := do
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySize, bytes) ← decodeUIntLE 8 bytes
  pure ({ mdEntryPx, mdEntrySize }, bytes)

@[simp] theorem encode_length (message : MarketDataSnapshotMessageMDEntriesBidsGroup) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : MarketDataSnapshotMessageMDEntriesBidsGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataSnapshotMessageMDEntriesBidsGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketDataSnapshotMessageMDEntriesBidsGroup

/-- Market Data Snapshot Message M D Entries Bids Groups -/
structure MarketDataSnapshotMessageMDEntriesBidsGroups where
  blockLengthUint8 : BitVec 8
  marketDataSnapshotMessageMDEntriesBidsGroup : Bounded 2 MarketDataSnapshotMessageMDEntriesBidsGroup
  deriving DecidableEq, Repr

namespace MarketDataSnapshotMessageMDEntriesBidsGroups

def encode (message : MarketDataSnapshotMessageMDEntriesBidsGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.marketDataSnapshotMessageMDEntriesBidsGroup.val.length)
    ++ (encodeMany MarketDataSnapshotMessageMDEntriesBidsGroup.encode message.marketDataSnapshotMessageMDEntriesBidsGroup.val))

def decode (bytes : List UInt8) : Option (MarketDataSnapshotMessageMDEntriesBidsGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint16, bytes) ← decodeUIntLE 2 bytes
  let (marketDataSnapshotMessageMDEntriesBidsGroup_, bytes) ← decodeMany MarketDataSnapshotMessageMDEntriesBidsGroup.decode numInGroupUint16.toNat bytes
  if fits_marketDataSnapshotMessageMDEntriesBidsGroup : marketDataSnapshotMessageMDEntriesBidsGroup_.length < 256 ^ 2 then
    pure ({ blockLengthUint8, marketDataSnapshotMessageMDEntriesBidsGroup := ⟨marketDataSnapshotMessageMDEntriesBidsGroup_, fits_marketDataSnapshotMessageMDEntriesBidsGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataSnapshotMessageMDEntriesBidsGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataSnapshotMessageMDEntriesBidsGroups) : (encode message).length ≤ 1048563 := by
  have bound_marketDataSnapshotMessageMDEntriesBidsGroup := message.marketDataSnapshotMessageMDEntriesBidsGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length, encodeMany_length_const MarketDataSnapshotMessageMDEntriesBidsGroup.encode 16 MarketDataSnapshotMessageMDEntriesBidsGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataSnapshotMessageMDEntriesBidsGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 MarketDataSnapshotMessageMDEntriesBidsGroup.encode MarketDataSnapshotMessageMDEntriesBidsGroup.decode MarketDataSnapshotMessageMDEntriesBidsGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataSnapshotMessageMDEntriesBidsGroup.length_lt]
  rfl

end MarketDataSnapshotMessageMDEntriesBidsGroups

/-- Market Data Snapshot Message M D Entries Asks Group: 16 bytes -/
structure MarketDataSnapshotMessageMDEntriesAsksGroup where
  mdEntryPx : BitVec 64
  mdEntrySize : BitVec 64
  deriving DecidableEq, Repr

namespace MarketDataSnapshotMessageMDEntriesAsksGroup

def encode (message : MarketDataSnapshotMessageMDEntriesAsksGroup) : List UInt8 :=
  encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySize)

def decode (bytes : List UInt8) : Option (MarketDataSnapshotMessageMDEntriesAsksGroup × List UInt8) := do
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySize, bytes) ← decodeUIntLE 8 bytes
  pure ({ mdEntryPx, mdEntrySize }, bytes)

@[simp] theorem encode_length (message : MarketDataSnapshotMessageMDEntriesAsksGroup) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : MarketDataSnapshotMessageMDEntriesAsksGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataSnapshotMessageMDEntriesAsksGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketDataSnapshotMessageMDEntriesAsksGroup

/-- Market Data Snapshot Message M D Entries Asks Groups -/
structure MarketDataSnapshotMessageMDEntriesAsksGroups where
  blockLengthUint8 : BitVec 8
  marketDataSnapshotMessageMDEntriesAsksGroup : Bounded 2 MarketDataSnapshotMessageMDEntriesAsksGroup
  deriving DecidableEq, Repr

namespace MarketDataSnapshotMessageMDEntriesAsksGroups

def encode (message : MarketDataSnapshotMessageMDEntriesAsksGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.marketDataSnapshotMessageMDEntriesAsksGroup.val.length)
    ++ (encodeMany MarketDataSnapshotMessageMDEntriesAsksGroup.encode message.marketDataSnapshotMessageMDEntriesAsksGroup.val))

def decode (bytes : List UInt8) : Option (MarketDataSnapshotMessageMDEntriesAsksGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint16, bytes) ← decodeUIntLE 2 bytes
  let (marketDataSnapshotMessageMDEntriesAsksGroup_, bytes) ← decodeMany MarketDataSnapshotMessageMDEntriesAsksGroup.decode numInGroupUint16.toNat bytes
  if fits_marketDataSnapshotMessageMDEntriesAsksGroup : marketDataSnapshotMessageMDEntriesAsksGroup_.length < 256 ^ 2 then
    pure ({ blockLengthUint8, marketDataSnapshotMessageMDEntriesAsksGroup := ⟨marketDataSnapshotMessageMDEntriesAsksGroup_, fits_marketDataSnapshotMessageMDEntriesAsksGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataSnapshotMessageMDEntriesAsksGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataSnapshotMessageMDEntriesAsksGroups) : (encode message).length ≤ 1048563 := by
  have bound_marketDataSnapshotMessageMDEntriesAsksGroup := message.marketDataSnapshotMessageMDEntriesAsksGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length, encodeMany_length_const MarketDataSnapshotMessageMDEntriesAsksGroup.encode 16 MarketDataSnapshotMessageMDEntriesAsksGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataSnapshotMessageMDEntriesAsksGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 MarketDataSnapshotMessageMDEntriesAsksGroup.encode MarketDataSnapshotMessageMDEntriesAsksGroup.decode MarketDataSnapshotMessageMDEntriesAsksGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataSnapshotMessageMDEntriesAsksGroup.length_lt]
  rfl

end MarketDataSnapshotMessageMDEntriesAsksGroups

/-- Market Data Snapshot Message -/
structure MarketDataSnapshotMessage where
  lastBookUpdateIdOptional : BitVec 64
  priceExponent : BitVec 8
  qtyExponent : BitVec 8
  marketDataSnapshotMessageMDEntriesBidsGroups : MarketDataSnapshotMessageMDEntriesBidsGroups
  marketDataSnapshotMessageMDEntriesAsksGroups : MarketDataSnapshotMessageMDEntriesAsksGroups
  symbol : Symbol
  deriving DecidableEq, Repr

namespace MarketDataSnapshotMessage

def encode (message : MarketDataSnapshotMessage) : List UInt8 :=
  encodeUIntLE 8 message.lastBookUpdateIdOptional
    ++ (encodeUInt 1 message.priceExponent
    ++ (encodeUInt 1 message.qtyExponent
    ++ (MarketDataSnapshotMessageMDEntriesBidsGroups.encode message.marketDataSnapshotMessageMDEntriesBidsGroups
    ++ (MarketDataSnapshotMessageMDEntriesAsksGroups.encode message.marketDataSnapshotMessageMDEntriesAsksGroups
    ++ (Symbol.encode message.symbol)))))

def decode (bytes : List UInt8) : Option (MarketDataSnapshotMessage × List UInt8) := do
  let (lastBookUpdateIdOptional, bytes) ← decodeUIntLE 8 bytes
  let (priceExponent, bytes) ← decodeUInt 1 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (marketDataSnapshotMessageMDEntriesBidsGroups, bytes) ← MarketDataSnapshotMessageMDEntriesBidsGroups.decode bytes
  let (marketDataSnapshotMessageMDEntriesAsksGroups, bytes) ← MarketDataSnapshotMessageMDEntriesAsksGroups.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ lastBookUpdateIdOptional, priceExponent, qtyExponent, marketDataSnapshotMessageMDEntriesBidsGroups, marketDataSnapshotMessageMDEntriesAsksGroups, symbol }, bytes)

theorem encode_length_pos (message : MarketDataSnapshotMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataSnapshotMessage) : (encode message).length ≤ 2097392 := by
  have bound_marketDataSnapshotMessageMDEntriesBidsGroups := MarketDataSnapshotMessageMDEntriesBidsGroups.encode_length_le message.marketDataSnapshotMessageMDEntriesBidsGroups
  have bound_marketDataSnapshotMessageMDEntriesAsksGroups := MarketDataSnapshotMessageMDEntriesAsksGroups.encode_length_le message.marketDataSnapshotMessageMDEntriesAsksGroups
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketDataSnapshotMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, MarketDataSnapshotMessageMDEntriesBidsGroups.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, MarketDataSnapshotMessageMDEntriesAsksGroups.decode_encode, some_bind]
  dsimp only
  rw [Symbol.decode_encode, some_bind]
  rfl

end MarketDataSnapshotMessage

/-- Market Data Incremental Trade Message M D Entries Group: 25 bytes -/
structure MarketDataIncrementalTradeMessageMDEntriesGroup where
  tradeId : BitVec 64
  mdEntryPx : BitVec 64
  mdEntrySize : BitVec 64
  aggressorSide : AggressorSide
  deriving DecidableEq, Repr

namespace MarketDataIncrementalTradeMessageMDEntriesGroup

def encode (message : MarketDataIncrementalTradeMessageMDEntriesGroup) : List UInt8 :=
  encodeUIntLE 8 message.tradeId
    ++ (encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySize
    ++ (AggressorSide.encode message.aggressorSide)))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalTradeMessageMDEntriesGroup × List UInt8) := do
  let (tradeId, bytes) ← decodeUIntLE 8 bytes
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySize, bytes) ← decodeUIntLE 8 bytes
  let (aggressorSide, bytes) ← AggressorSide.decode bytes
  pure ({ tradeId, mdEntryPx, mdEntrySize, aggressorSide }, bytes)

@[simp] theorem encode_length (message : MarketDataIncrementalTradeMessageMDEntriesGroup) : (encode message).length = 25 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, AggressorSide.encode_length]

theorem encode_length_pos (message : MarketDataIncrementalTradeMessageMDEntriesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataIncrementalTradeMessageMDEntriesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [AggressorSide.decode_encode, some_bind]
  rfl

end MarketDataIncrementalTradeMessageMDEntriesGroup

/-- Market Data Incremental Trade Message M D Entries Groups -/
structure MarketDataIncrementalTradeMessageMDEntriesGroups where
  blockLengthUint16 : BitVec 16
  marketDataIncrementalTradeMessageMDEntriesGroup : Bounded 4 MarketDataIncrementalTradeMessageMDEntriesGroup
  deriving DecidableEq, Repr

namespace MarketDataIncrementalTradeMessageMDEntriesGroups

def encode (message : MarketDataIncrementalTradeMessageMDEntriesGroups) : List UInt8 :=
  encodeUIntLE 2 message.blockLengthUint16
    ++ (encodeUIntLE 4 (BitVec.ofNat (8 * 4) message.marketDataIncrementalTradeMessageMDEntriesGroup.val.length)
    ++ (encodeMany MarketDataIncrementalTradeMessageMDEntriesGroup.encode message.marketDataIncrementalTradeMessageMDEntriesGroup.val))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalTradeMessageMDEntriesGroups × List UInt8) := do
  let (blockLengthUint16, bytes) ← decodeUIntLE 2 bytes
  let (numInGroupUint32, bytes) ← decodeUIntLE 4 bytes
  let (marketDataIncrementalTradeMessageMDEntriesGroup_, bytes) ← decodeMany MarketDataIncrementalTradeMessageMDEntriesGroup.decode numInGroupUint32.toNat bytes
  if fits_marketDataIncrementalTradeMessageMDEntriesGroup : marketDataIncrementalTradeMessageMDEntriesGroup_.length < 256 ^ 4 then
    pure ({ blockLengthUint16, marketDataIncrementalTradeMessageMDEntriesGroup := ⟨marketDataIncrementalTradeMessageMDEntriesGroup_, fits_marketDataIncrementalTradeMessageMDEntriesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataIncrementalTradeMessageMDEntriesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalTradeMessageMDEntriesGroups) : (encode message).length ≤ 107374182381 := by
  have bound_marketDataIncrementalTradeMessageMDEntriesGroup := message.marketDataIncrementalTradeMessageMDEntriesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeMany_length_const MarketDataIncrementalTradeMessageMDEntriesGroup.encode 25 MarketDataIncrementalTradeMessageMDEntriesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalTradeMessageMDEntriesGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 4 MarketDataIncrementalTradeMessageMDEntriesGroup.encode MarketDataIncrementalTradeMessageMDEntriesGroup.decode MarketDataIncrementalTradeMessageMDEntriesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataIncrementalTradeMessageMDEntriesGroup.length_lt]
  rfl

end MarketDataIncrementalTradeMessageMDEntriesGroups

/-- Market Data Incremental Trade Message -/
structure MarketDataIncrementalTradeMessage where
  transactTime : BitVec 64
  priceExponent : BitVec 8
  qtyExponent : BitVec 8
  marketDataIncrementalTradeMessageMDEntriesGroups : MarketDataIncrementalTradeMessageMDEntriesGroups
  symbol : Symbol
  deriving DecidableEq, Repr

namespace MarketDataIncrementalTradeMessage

def encode (message : MarketDataIncrementalTradeMessage) : List UInt8 :=
  encodeUIntLE 8 message.transactTime
    ++ (encodeUInt 1 message.priceExponent
    ++ (encodeUInt 1 message.qtyExponent
    ++ (MarketDataIncrementalTradeMessageMDEntriesGroups.encode message.marketDataIncrementalTradeMessageMDEntriesGroups
    ++ (Symbol.encode message.symbol))))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalTradeMessage × List UInt8) := do
  let (transactTime, bytes) ← decodeUIntLE 8 bytes
  let (priceExponent, bytes) ← decodeUInt 1 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (marketDataIncrementalTradeMessageMDEntriesGroups, bytes) ← MarketDataIncrementalTradeMessageMDEntriesGroups.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ transactTime, priceExponent, qtyExponent, marketDataIncrementalTradeMessageMDEntriesGroups, symbol }, bytes)

theorem encode_length_pos (message : MarketDataIncrementalTradeMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalTradeMessage) : (encode message).length ≤ 107374182647 := by
  have bound_marketDataIncrementalTradeMessageMDEntriesGroups := MarketDataIncrementalTradeMessageMDEntriesGroups.encode_length_le message.marketDataIncrementalTradeMessageMDEntriesGroups
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalTradeMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, MarketDataIncrementalTradeMessageMDEntriesGroups.decode_encode, some_bind]
  dsimp only
  rw [Symbol.decode_encode, some_bind]
  rfl

end MarketDataIncrementalTradeMessage

/-- Market Data Incremental Book Ticker Message M D Entries Bids Group: 16 bytes -/
structure MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup where
  mdEntryPx : BitVec 64
  mdEntrySizeOptional : BitVec 64
  deriving DecidableEq, Repr

namespace MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup

def encode (message : MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup) : List UInt8 :=
  encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySizeOptional)

def decode (bytes : List UInt8) : Option (MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup × List UInt8) := do
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySizeOptional, bytes) ← decodeUIntLE 8 bytes
  pure ({ mdEntryPx, mdEntrySizeOptional }, bytes)

@[simp] theorem encode_length (message : MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup

/-- Market Data Incremental Book Ticker Message M D Entries Bids Groups -/
structure MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups where
  blockLengthUint8 : BitVec 8
  marketDataIncrementalBookTickerMessageMDEntriesBidsGroup : Bounded 1 MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup
  deriving DecidableEq, Repr

namespace MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups

def encode (message : MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.marketDataIncrementalBookTickerMessageMDEntriesBidsGroup.val.length)
    ++ (encodeMany MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup.encode message.marketDataIncrementalBookTickerMessageMDEntriesBidsGroup.val))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint8, bytes) ← decodeUInt 1 bytes
  let (marketDataIncrementalBookTickerMessageMDEntriesBidsGroup_, bytes) ← decodeMany MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup.decode numInGroupUint8.toNat bytes
  if fits_marketDataIncrementalBookTickerMessageMDEntriesBidsGroup : marketDataIncrementalBookTickerMessageMDEntriesBidsGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, marketDataIncrementalBookTickerMessageMDEntriesBidsGroup := ⟨marketDataIncrementalBookTickerMessageMDEntriesBidsGroup_, fits_marketDataIncrementalBookTickerMessageMDEntriesBidsGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups) : (encode message).length ≤ 4082 := by
  have bound_marketDataIncrementalBookTickerMessageMDEntriesBidsGroup := message.marketDataIncrementalBookTickerMessageMDEntriesBidsGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup.encode 16 MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup.encode MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup.decode MarketDataIncrementalBookTickerMessageMDEntriesBidsGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataIncrementalBookTickerMessageMDEntriesBidsGroup.length_lt]
  rfl

end MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups

/-- Market Data Incremental Book Ticker Message M D Entries Asks Group: 16 bytes -/
structure MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup where
  mdEntryPx : BitVec 64
  mdEntrySizeOptional : BitVec 64
  deriving DecidableEq, Repr

namespace MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup

def encode (message : MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup) : List UInt8 :=
  encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySizeOptional)

def decode (bytes : List UInt8) : Option (MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup × List UInt8) := do
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySizeOptional, bytes) ← decodeUIntLE 8 bytes
  pure ({ mdEntryPx, mdEntrySizeOptional }, bytes)

@[simp] theorem encode_length (message : MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup

/-- Market Data Incremental Book Ticker Message M D Entries Asks Groups -/
structure MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups where
  blockLengthUint8 : BitVec 8
  marketDataIncrementalBookTickerMessageMDEntriesAsksGroup : Bounded 1 MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup
  deriving DecidableEq, Repr

namespace MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups

def encode (message : MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.marketDataIncrementalBookTickerMessageMDEntriesAsksGroup.val.length)
    ++ (encodeMany MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup.encode message.marketDataIncrementalBookTickerMessageMDEntriesAsksGroup.val))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint8, bytes) ← decodeUInt 1 bytes
  let (marketDataIncrementalBookTickerMessageMDEntriesAsksGroup_, bytes) ← decodeMany MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup.decode numInGroupUint8.toNat bytes
  if fits_marketDataIncrementalBookTickerMessageMDEntriesAsksGroup : marketDataIncrementalBookTickerMessageMDEntriesAsksGroup_.length < 256 ^ 1 then
    pure ({ blockLengthUint8, marketDataIncrementalBookTickerMessageMDEntriesAsksGroup := ⟨marketDataIncrementalBookTickerMessageMDEntriesAsksGroup_, fits_marketDataIncrementalBookTickerMessageMDEntriesAsksGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups) : (encode message).length ≤ 4082 := by
  have bound_marketDataIncrementalBookTickerMessageMDEntriesAsksGroup := message.marketDataIncrementalBookTickerMessageMDEntriesAsksGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup.encode 16 MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup.encode MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup.decode MarketDataIncrementalBookTickerMessageMDEntriesAsksGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataIncrementalBookTickerMessageMDEntriesAsksGroup.length_lt]
  rfl

end MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups

/-- Market Data Incremental Book Ticker Message -/
structure MarketDataIncrementalBookTickerMessage where
  lastBookUpdateId : BitVec 64
  priceExponent : BitVec 8
  qtyExponent : BitVec 8
  marketDataIncrementalBookTickerMessageMDEntriesBidsGroups : MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups
  marketDataIncrementalBookTickerMessageMDEntriesAsksGroups : MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups
  symbol : Symbol
  deriving DecidableEq, Repr

namespace MarketDataIncrementalBookTickerMessage

def encode (message : MarketDataIncrementalBookTickerMessage) : List UInt8 :=
  encodeUIntLE 8 message.lastBookUpdateId
    ++ (encodeUInt 1 message.priceExponent
    ++ (encodeUInt 1 message.qtyExponent
    ++ (MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups.encode message.marketDataIncrementalBookTickerMessageMDEntriesBidsGroups
    ++ (MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups.encode message.marketDataIncrementalBookTickerMessageMDEntriesAsksGroups
    ++ (Symbol.encode message.symbol)))))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalBookTickerMessage × List UInt8) := do
  let (lastBookUpdateId, bytes) ← decodeUIntLE 8 bytes
  let (priceExponent, bytes) ← decodeUInt 1 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (marketDataIncrementalBookTickerMessageMDEntriesBidsGroups, bytes) ← MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups.decode bytes
  let (marketDataIncrementalBookTickerMessageMDEntriesAsksGroups, bytes) ← MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ lastBookUpdateId, priceExponent, qtyExponent, marketDataIncrementalBookTickerMessageMDEntriesBidsGroups, marketDataIncrementalBookTickerMessageMDEntriesAsksGroups, symbol }, bytes)

theorem encode_length_pos (message : MarketDataIncrementalBookTickerMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalBookTickerMessage) : (encode message).length ≤ 8430 := by
  have bound_marketDataIncrementalBookTickerMessageMDEntriesBidsGroups := MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups.encode_length_le message.marketDataIncrementalBookTickerMessageMDEntriesBidsGroups
  have bound_marketDataIncrementalBookTickerMessageMDEntriesAsksGroups := MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups.encode_length_le message.marketDataIncrementalBookTickerMessageMDEntriesAsksGroups
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalBookTickerMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, MarketDataIncrementalBookTickerMessageMDEntriesBidsGroups.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, MarketDataIncrementalBookTickerMessageMDEntriesAsksGroups.decode_encode, some_bind]
  dsimp only
  rw [Symbol.decode_encode, some_bind]
  rfl

end MarketDataIncrementalBookTickerMessage

/-- Market Data Incremental Depth Message M D Entries Bids Group: 16 bytes -/
structure MarketDataIncrementalDepthMessageMDEntriesBidsGroup where
  mdEntryPx : BitVec 64
  mdEntrySizeOptional : BitVec 64
  deriving DecidableEq, Repr

namespace MarketDataIncrementalDepthMessageMDEntriesBidsGroup

def encode (message : MarketDataIncrementalDepthMessageMDEntriesBidsGroup) : List UInt8 :=
  encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySizeOptional)

def decode (bytes : List UInt8) : Option (MarketDataIncrementalDepthMessageMDEntriesBidsGroup × List UInt8) := do
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySizeOptional, bytes) ← decodeUIntLE 8 bytes
  pure ({ mdEntryPx, mdEntrySizeOptional }, bytes)

@[simp] theorem encode_length (message : MarketDataIncrementalDepthMessageMDEntriesBidsGroup) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : MarketDataIncrementalDepthMessageMDEntriesBidsGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataIncrementalDepthMessageMDEntriesBidsGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketDataIncrementalDepthMessageMDEntriesBidsGroup

/-- Market Data Incremental Depth Message M D Entries Bids Groups -/
structure MarketDataIncrementalDepthMessageMDEntriesBidsGroups where
  blockLengthUint8 : BitVec 8
  marketDataIncrementalDepthMessageMDEntriesBidsGroup : Bounded 2 MarketDataIncrementalDepthMessageMDEntriesBidsGroup
  deriving DecidableEq, Repr

namespace MarketDataIncrementalDepthMessageMDEntriesBidsGroups

def encode (message : MarketDataIncrementalDepthMessageMDEntriesBidsGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.marketDataIncrementalDepthMessageMDEntriesBidsGroup.val.length)
    ++ (encodeMany MarketDataIncrementalDepthMessageMDEntriesBidsGroup.encode message.marketDataIncrementalDepthMessageMDEntriesBidsGroup.val))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalDepthMessageMDEntriesBidsGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint16, bytes) ← decodeUIntLE 2 bytes
  let (marketDataIncrementalDepthMessageMDEntriesBidsGroup_, bytes) ← decodeMany MarketDataIncrementalDepthMessageMDEntriesBidsGroup.decode numInGroupUint16.toNat bytes
  if fits_marketDataIncrementalDepthMessageMDEntriesBidsGroup : marketDataIncrementalDepthMessageMDEntriesBidsGroup_.length < 256 ^ 2 then
    pure ({ blockLengthUint8, marketDataIncrementalDepthMessageMDEntriesBidsGroup := ⟨marketDataIncrementalDepthMessageMDEntriesBidsGroup_, fits_marketDataIncrementalDepthMessageMDEntriesBidsGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataIncrementalDepthMessageMDEntriesBidsGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalDepthMessageMDEntriesBidsGroups) : (encode message).length ≤ 1048563 := by
  have bound_marketDataIncrementalDepthMessageMDEntriesBidsGroup := message.marketDataIncrementalDepthMessageMDEntriesBidsGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length, encodeMany_length_const MarketDataIncrementalDepthMessageMDEntriesBidsGroup.encode 16 MarketDataIncrementalDepthMessageMDEntriesBidsGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalDepthMessageMDEntriesBidsGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 MarketDataIncrementalDepthMessageMDEntriesBidsGroup.encode MarketDataIncrementalDepthMessageMDEntriesBidsGroup.decode MarketDataIncrementalDepthMessageMDEntriesBidsGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataIncrementalDepthMessageMDEntriesBidsGroup.length_lt]
  rfl

end MarketDataIncrementalDepthMessageMDEntriesBidsGroups

/-- Market Data Incremental Depth Message M D Entries Asks Group: 16 bytes -/
structure MarketDataIncrementalDepthMessageMDEntriesAsksGroup where
  mdEntryPx : BitVec 64
  mdEntrySizeOptional : BitVec 64
  deriving DecidableEq, Repr

namespace MarketDataIncrementalDepthMessageMDEntriesAsksGroup

def encode (message : MarketDataIncrementalDepthMessageMDEntriesAsksGroup) : List UInt8 :=
  encodeUIntLE 8 message.mdEntryPx
    ++ (encodeUIntLE 8 message.mdEntrySizeOptional)

def decode (bytes : List UInt8) : Option (MarketDataIncrementalDepthMessageMDEntriesAsksGroup × List UInt8) := do
  let (mdEntryPx, bytes) ← decodeUIntLE 8 bytes
  let (mdEntrySizeOptional, bytes) ← decodeUIntLE 8 bytes
  pure ({ mdEntryPx, mdEntrySizeOptional }, bytes)

@[simp] theorem encode_length (message : MarketDataIncrementalDepthMessageMDEntriesAsksGroup) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : MarketDataIncrementalDepthMessageMDEntriesAsksGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataIncrementalDepthMessageMDEntriesAsksGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketDataIncrementalDepthMessageMDEntriesAsksGroup

/-- Market Data Incremental Depth Message M D Entries Asks Groups -/
structure MarketDataIncrementalDepthMessageMDEntriesAsksGroups where
  blockLengthUint8 : BitVec 8
  marketDataIncrementalDepthMessageMDEntriesAsksGroup : Bounded 2 MarketDataIncrementalDepthMessageMDEntriesAsksGroup
  deriving DecidableEq, Repr

namespace MarketDataIncrementalDepthMessageMDEntriesAsksGroups

def encode (message : MarketDataIncrementalDepthMessageMDEntriesAsksGroups) : List UInt8 :=
  encodeUInt 1 message.blockLengthUint8
    ++ (encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.marketDataIncrementalDepthMessageMDEntriesAsksGroup.val.length)
    ++ (encodeMany MarketDataIncrementalDepthMessageMDEntriesAsksGroup.encode message.marketDataIncrementalDepthMessageMDEntriesAsksGroup.val))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalDepthMessageMDEntriesAsksGroups × List UInt8) := do
  let (blockLengthUint8, bytes) ← decodeUInt 1 bytes
  let (numInGroupUint16, bytes) ← decodeUIntLE 2 bytes
  let (marketDataIncrementalDepthMessageMDEntriesAsksGroup_, bytes) ← decodeMany MarketDataIncrementalDepthMessageMDEntriesAsksGroup.decode numInGroupUint16.toNat bytes
  if fits_marketDataIncrementalDepthMessageMDEntriesAsksGroup : marketDataIncrementalDepthMessageMDEntriesAsksGroup_.length < 256 ^ 2 then
    pure ({ blockLengthUint8, marketDataIncrementalDepthMessageMDEntriesAsksGroup := ⟨marketDataIncrementalDepthMessageMDEntriesAsksGroup_, fits_marketDataIncrementalDepthMessageMDEntriesAsksGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataIncrementalDepthMessageMDEntriesAsksGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalDepthMessageMDEntriesAsksGroups) : (encode message).length ≤ 1048563 := by
  have bound_marketDataIncrementalDepthMessageMDEntriesAsksGroup := message.marketDataIncrementalDepthMessageMDEntriesAsksGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeUIntLE_length, encodeMany_length_const MarketDataIncrementalDepthMessageMDEntriesAsksGroup.encode 16 MarketDataIncrementalDepthMessageMDEntriesAsksGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalDepthMessageMDEntriesAsksGroups) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 MarketDataIncrementalDepthMessageMDEntriesAsksGroup.encode MarketDataIncrementalDepthMessageMDEntriesAsksGroup.decode MarketDataIncrementalDepthMessageMDEntriesAsksGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataIncrementalDepthMessageMDEntriesAsksGroup.length_lt]
  rfl

end MarketDataIncrementalDepthMessageMDEntriesAsksGroups

/-- Market Data Incremental Depth Message -/
structure MarketDataIncrementalDepthMessage where
  firstBookUpdateId : BitVec 64
  lastBookUpdateId : BitVec 64
  priceExponent : BitVec 8
  qtyExponent : BitVec 8
  marketDataIncrementalDepthMessageMDEntriesBidsGroups : MarketDataIncrementalDepthMessageMDEntriesBidsGroups
  marketDataIncrementalDepthMessageMDEntriesAsksGroups : MarketDataIncrementalDepthMessageMDEntriesAsksGroups
  symbol : Symbol
  deriving DecidableEq, Repr

namespace MarketDataIncrementalDepthMessage

def encode (message : MarketDataIncrementalDepthMessage) : List UInt8 :=
  encodeUIntLE 8 message.firstBookUpdateId
    ++ (encodeUIntLE 8 message.lastBookUpdateId
    ++ (encodeUInt 1 message.priceExponent
    ++ (encodeUInt 1 message.qtyExponent
    ++ (MarketDataIncrementalDepthMessageMDEntriesBidsGroups.encode message.marketDataIncrementalDepthMessageMDEntriesBidsGroups
    ++ (MarketDataIncrementalDepthMessageMDEntriesAsksGroups.encode message.marketDataIncrementalDepthMessageMDEntriesAsksGroups
    ++ (Symbol.encode message.symbol))))))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalDepthMessage × List UInt8) := do
  let (firstBookUpdateId, bytes) ← decodeUIntLE 8 bytes
  let (lastBookUpdateId, bytes) ← decodeUIntLE 8 bytes
  let (priceExponent, bytes) ← decodeUInt 1 bytes
  let (qtyExponent, bytes) ← decodeUInt 1 bytes
  let (marketDataIncrementalDepthMessageMDEntriesBidsGroups, bytes) ← MarketDataIncrementalDepthMessageMDEntriesBidsGroups.decode bytes
  let (marketDataIncrementalDepthMessageMDEntriesAsksGroups, bytes) ← MarketDataIncrementalDepthMessageMDEntriesAsksGroups.decode bytes
  let (symbol, bytes) ← Symbol.decode bytes
  pure ({ firstBookUpdateId, lastBookUpdateId, priceExponent, qtyExponent, marketDataIncrementalDepthMessageMDEntriesBidsGroups, marketDataIncrementalDepthMessageMDEntriesAsksGroups, symbol }, bytes)

theorem encode_length_pos (message : MarketDataIncrementalDepthMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalDepthMessage) : (encode message).length ≤ 2097400 := by
  have bound_marketDataIncrementalDepthMessageMDEntriesBidsGroups := MarketDataIncrementalDepthMessageMDEntriesBidsGroups.encode_length_le message.marketDataIncrementalDepthMessageMDEntriesBidsGroups
  have bound_marketDataIncrementalDepthMessageMDEntriesAsksGroups := MarketDataIncrementalDepthMessageMDEntriesAsksGroups.encode_length_le message.marketDataIncrementalDepthMessageMDEntriesAsksGroups
  have bound_symbol := Symbol.encode_length_le message.symbol
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalDepthMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, MarketDataIncrementalDepthMessageMDEntriesBidsGroups.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, MarketDataIncrementalDepthMessageMDEntriesAsksGroups.decode_encode, some_bind]
  dsimp only
  rw [Symbol.decode_encode, some_bind]
  rfl

end MarketDataIncrementalDepthMessage

/-- Headline -/
structure Headline where
  headlineData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace Headline

def encode (message : Headline) : List UInt8 :=
  encodeUIntLE 2 (BitVec.ofNat (8 * 2) message.headlineData.val.length)
    ++ (encodeMany Byte.encode message.headlineData.val)

def decode (bytes : List UInt8) : Option (Headline × List UInt8) := do
  let (headlineLength, bytes) ← decodeUIntLE 2 bytes
  let (headlineData_, bytes) ← decodeMany Byte.decode headlineLength.toNat bytes
  if fits_headlineData : headlineData_.length < 256 ^ 2 then
    pure ({ headlineData := ⟨headlineData_, fits_headlineData⟩ }, bytes)
  else none

theorem encode_length_pos (message : Headline) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Headline) : (encode message).length ≤ 65537 := by
  have bound_headlineData := message.headlineData.length_lt
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : Headline) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.headlineData.length_lt]
  rfl

end Headline

/-- News Message -/
structure NewsMessage where
  headline : Headline
  deriving DecidableEq, Repr

namespace NewsMessage

def encode (message : NewsMessage) : List UInt8 :=
  Headline.encode message.headline

def decode (bytes : List UInt8) : Option (NewsMessage × List UInt8) := do
  let (headline, bytes) ← Headline.decode bytes
  pure ({ headline }, bytes)

theorem encode_length_pos (message : NewsMessage) : (encode message).length > 0 := by
  have positive := Headline.encode_length_pos message.headline
  unfold encode
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : NewsMessage) : (encode message).length ≤ 65537 := by
  have bound_headline := Headline.encode_length_le message.headline
  unfold encode
  omega

@[simp] theorem decode_encode (message : NewsMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [Headline.decode_encode, some_bind]
  rfl

end NewsMessage

/-- Any Payload, selected by Template Id -/
inductive Payload where
  | heartbeatMessage (message : HeartbeatMessage) -- 20001
  | testRequestMessage (message : TestRequestMessage) -- 20002
  | rejectMessage (message : RejectMessage) -- 20003
  | logoutMessage (message : LogoutMessage) -- 20004
  | executionReportAckMessage (message : ExecutionReportAckMessage) -- 198
  | executionReportMessage (message : ExecutionReportMessage) -- 98
  | orderCancelRejectMessage (message : OrderCancelRejectMessage) -- 96
  | orderCancelRequestAndNewOrderSingleMessage (message : OrderCancelRequestAndNewOrderSingleMessage) -- 97
  | logonMessage (message : LogonMessage) -- 20008
  | logonAckMessage (message : LogonAckMessage) -- 20009
  | newOrderSingleMessage (message : NewOrderSingleMessage) -- 99
  | newOrderListMessage (message : NewOrderListMessage) -- 100
  | orderCancelRequestMessage (message : OrderCancelRequestMessage) -- 101
  | listStatusMessage (message : ListStatusMessage) -- 102
  | orderMassCancelRequestMessage (message : OrderMassCancelRequestMessage) -- 103
  | orderMassCancelReportMessage (message : OrderMassCancelReportMessage) -- 104
  | orderAmendKeepPriorityRequestMessage (message : OrderAmendKeepPriorityRequestMessage) -- 105
  | orderAmendRejectMessage (message : OrderAmendRejectMessage) -- 106
  | limitQueryMessage (message : LimitQueryMessage) -- 120
  | limitResponseMessage (message : LimitResponseMessage) -- 121
  | instrumentListRequestMessage (message : InstrumentListRequestMessage) -- 200
  | instrumentListMessage (message : InstrumentListMessage) -- 201
  | marketDataRequestMessage (message : MarketDataRequestMessage) -- 202
  | marketDataRequestRejectMessage (message : MarketDataRequestRejectMessage) -- 203
  | marketDataSnapshotMessage (message : MarketDataSnapshotMessage) -- 204
  | marketDataIncrementalTradeMessage (message : MarketDataIncrementalTradeMessage) -- 205
  | marketDataIncrementalBookTickerMessage (message : MarketDataIncrementalBookTickerMessage) -- 206
  | marketDataIncrementalDepthMessage (message : MarketDataIncrementalDepthMessage) -- 207
  | newsMessage (message : NewsMessage) -- 20100
  deriving DecidableEq, Repr

namespace Payload

/-- The Template Id each message is sent under -/
def tag : Payload → BitVec 16
  | .heartbeatMessage _ => 20001
  | .testRequestMessage _ => 20002
  | .rejectMessage _ => 20003
  | .logoutMessage _ => 20004
  | .executionReportAckMessage _ => 198
  | .executionReportMessage _ => 98
  | .orderCancelRejectMessage _ => 96
  | .orderCancelRequestAndNewOrderSingleMessage _ => 97
  | .logonMessage _ => 20008
  | .logonAckMessage _ => 20009
  | .newOrderSingleMessage _ => 99
  | .newOrderListMessage _ => 100
  | .orderCancelRequestMessage _ => 101
  | .listStatusMessage _ => 102
  | .orderMassCancelRequestMessage _ => 103
  | .orderMassCancelReportMessage _ => 104
  | .orderAmendKeepPriorityRequestMessage _ => 105
  | .orderAmendRejectMessage _ => 106
  | .limitQueryMessage _ => 120
  | .limitResponseMessage _ => 121
  | .instrumentListRequestMessage _ => 200
  | .instrumentListMessage _ => 201
  | .marketDataRequestMessage _ => 202
  | .marketDataRequestRejectMessage _ => 203
  | .marketDataSnapshotMessage _ => 204
  | .marketDataIncrementalTradeMessage _ => 205
  | .marketDataIncrementalBookTickerMessage _ => 206
  | .marketDataIncrementalDepthMessage _ => 207
  | .newsMessage _ => 20100

def encode : Payload → List UInt8
  | .heartbeatMessage message => HeartbeatMessage.encode message
  | .testRequestMessage message => TestRequestMessage.encode message
  | .rejectMessage message => RejectMessage.encode message
  | .logoutMessage message => LogoutMessage.encode message
  | .executionReportAckMessage message => ExecutionReportAckMessage.encode message
  | .executionReportMessage message => ExecutionReportMessage.encode message
  | .orderCancelRejectMessage message => OrderCancelRejectMessage.encode message
  | .orderCancelRequestAndNewOrderSingleMessage message => OrderCancelRequestAndNewOrderSingleMessage.encode message
  | .logonMessage message => LogonMessage.encode message
  | .logonAckMessage message => LogonAckMessage.encode message
  | .newOrderSingleMessage message => NewOrderSingleMessage.encode message
  | .newOrderListMessage message => NewOrderListMessage.encode message
  | .orderCancelRequestMessage message => OrderCancelRequestMessage.encode message
  | .listStatusMessage message => ListStatusMessage.encode message
  | .orderMassCancelRequestMessage message => OrderMassCancelRequestMessage.encode message
  | .orderMassCancelReportMessage message => OrderMassCancelReportMessage.encode message
  | .orderAmendKeepPriorityRequestMessage message => OrderAmendKeepPriorityRequestMessage.encode message
  | .orderAmendRejectMessage message => OrderAmendRejectMessage.encode message
  | .limitQueryMessage message => LimitQueryMessage.encode message
  | .limitResponseMessage message => LimitResponseMessage.encode message
  | .instrumentListRequestMessage message => InstrumentListRequestMessage.encode message
  | .instrumentListMessage message => InstrumentListMessage.encode message
  | .marketDataRequestMessage message => MarketDataRequestMessage.encode message
  | .marketDataRequestRejectMessage message => MarketDataRequestRejectMessage.encode message
  | .marketDataSnapshotMessage message => MarketDataSnapshotMessage.encode message
  | .marketDataIncrementalTradeMessage message => MarketDataIncrementalTradeMessage.encode message
  | .marketDataIncrementalBookTickerMessage message => MarketDataIncrementalBookTickerMessage.encode message
  | .marketDataIncrementalDepthMessage message => MarketDataIncrementalDepthMessage.encode message
  | .newsMessage message => NewsMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 107374182647 := by
  cases message with
  | heartbeatMessage inner =>
    have bound_inner := HeartbeatMessage.encode_length_le inner
    simp only [encode]
    omega
  | testRequestMessage inner =>
    have bound_inner := TestRequestMessage.encode_length_le inner
    simp only [encode]
    omega
  | rejectMessage inner =>
    have bound_inner := RejectMessage.encode_length_le inner
    simp only [encode]
    omega
  | logoutMessage inner =>
    have bound_inner := LogoutMessage.encode_length_le inner
    simp only [encode]
    omega
  | executionReportAckMessage inner =>
    have bound_inner := ExecutionReportAckMessage.encode_length_le inner
    simp only [encode]
    omega
  | executionReportMessage inner =>
    have bound_inner := ExecutionReportMessage.encode_length_le inner
    simp only [encode]
    omega
  | orderCancelRejectMessage inner =>
    have bound_inner := OrderCancelRejectMessage.encode_length_le inner
    simp only [encode]
    omega
  | orderCancelRequestAndNewOrderSingleMessage inner =>
    have bound_inner := OrderCancelRequestAndNewOrderSingleMessage.encode_length_le inner
    simp only [encode]
    omega
  | logonMessage inner =>
    have bound_inner := LogonMessage.encode_length_le inner
    simp only [encode]
    omega
  | logonAckMessage inner =>
    have bound_inner := LogonAckMessage.encode_length_le inner
    simp only [encode]
    omega
  | newOrderSingleMessage inner =>
    have bound_inner := NewOrderSingleMessage.encode_length_le inner
    simp only [encode]
    omega
  | newOrderListMessage inner =>
    have bound_inner := NewOrderListMessage.encode_length_le inner
    simp only [encode]
    omega
  | orderCancelRequestMessage inner =>
    have bound_inner := OrderCancelRequestMessage.encode_length_le inner
    simp only [encode]
    omega
  | listStatusMessage inner =>
    have bound_inner := ListStatusMessage.encode_length_le inner
    simp only [encode]
    omega
  | orderMassCancelRequestMessage inner =>
    have bound_inner := OrderMassCancelRequestMessage.encode_length_le inner
    simp only [encode]
    omega
  | orderMassCancelReportMessage inner =>
    have bound_inner := OrderMassCancelReportMessage.encode_length_le inner
    simp only [encode]
    omega
  | orderAmendKeepPriorityRequestMessage inner =>
    have bound_inner := OrderAmendKeepPriorityRequestMessage.encode_length_le inner
    simp only [encode]
    omega
  | orderAmendRejectMessage inner =>
    have bound_inner := OrderAmendRejectMessage.encode_length_le inner
    simp only [encode]
    omega
  | limitQueryMessage inner =>
    have bound_inner := LimitQueryMessage.encode_length_le inner
    simp only [encode]
    omega
  | limitResponseMessage inner =>
    have bound_inner := LimitResponseMessage.encode_length_le inner
    simp only [encode]
    omega
  | instrumentListRequestMessage inner =>
    have bound_inner := InstrumentListRequestMessage.encode_length_le inner
    simp only [encode]
    omega
  | instrumentListMessage inner =>
    have bound_inner := InstrumentListMessage.encode_length_le inner
    simp only [encode]
    omega
  | marketDataRequestMessage inner =>
    have bound_inner := MarketDataRequestMessage.encode_length_le inner
    simp only [encode]
    omega
  | marketDataRequestRejectMessage inner =>
    have bound_inner := MarketDataRequestRejectMessage.encode_length_le inner
    simp only [encode]
    omega
  | marketDataSnapshotMessage inner =>
    have bound_inner := MarketDataSnapshotMessage.encode_length_le inner
    simp only [encode]
    omega
  | marketDataIncrementalTradeMessage inner =>
    have bound_inner := MarketDataIncrementalTradeMessage.encode_length_le inner
    simp only [encode]
    omega
  | marketDataIncrementalBookTickerMessage inner =>
    have bound_inner := MarketDataIncrementalBookTickerMessage.encode_length_le inner
    simp only [encode]
    omega
  | marketDataIncrementalDepthMessage inner =>
    have bound_inner := MarketDataIncrementalDepthMessage.encode_length_le inner
    simp only [encode]
    omega
  | newsMessage inner =>
    have bound_inner := NewsMessage.encode_length_le inner
    simp only [encode]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 20001 then (HeartbeatMessage.decode bytes).map fun (message, rest) => (.heartbeatMessage message, rest)
  else if tag = 20002 then (TestRequestMessage.decode bytes).map fun (message, rest) => (.testRequestMessage message, rest)
  else if tag = 20003 then (RejectMessage.decode bytes).map fun (message, rest) => (.rejectMessage message, rest)
  else if tag = 20004 then (LogoutMessage.decode bytes).map fun (message, rest) => (.logoutMessage message, rest)
  else if tag = 198 then (ExecutionReportAckMessage.decode bytes).map fun (message, rest) => (.executionReportAckMessage message, rest)
  else if tag = 98 then (ExecutionReportMessage.decode bytes).map fun (message, rest) => (.executionReportMessage message, rest)
  else if tag = 96 then (OrderCancelRejectMessage.decode bytes).map fun (message, rest) => (.orderCancelRejectMessage message, rest)
  else if tag = 97 then (OrderCancelRequestAndNewOrderSingleMessage.decode bytes).map fun (message, rest) => (.orderCancelRequestAndNewOrderSingleMessage message, rest)
  else if tag = 20008 then (LogonMessage.decode bytes).map fun (message, rest) => (.logonMessage message, rest)
  else if tag = 20009 then (LogonAckMessage.decode bytes).map fun (message, rest) => (.logonAckMessage message, rest)
  else if tag = 99 then (NewOrderSingleMessage.decode bytes).map fun (message, rest) => (.newOrderSingleMessage message, rest)
  else if tag = 100 then (NewOrderListMessage.decode bytes).map fun (message, rest) => (.newOrderListMessage message, rest)
  else if tag = 101 then (OrderCancelRequestMessage.decode bytes).map fun (message, rest) => (.orderCancelRequestMessage message, rest)
  else if tag = 102 then (ListStatusMessage.decode bytes).map fun (message, rest) => (.listStatusMessage message, rest)
  else if tag = 103 then (OrderMassCancelRequestMessage.decode bytes).map fun (message, rest) => (.orderMassCancelRequestMessage message, rest)
  else if tag = 104 then (OrderMassCancelReportMessage.decode bytes).map fun (message, rest) => (.orderMassCancelReportMessage message, rest)
  else if tag = 105 then (OrderAmendKeepPriorityRequestMessage.decode bytes).map fun (message, rest) => (.orderAmendKeepPriorityRequestMessage message, rest)
  else if tag = 106 then (OrderAmendRejectMessage.decode bytes).map fun (message, rest) => (.orderAmendRejectMessage message, rest)
  else if tag = 120 then (LimitQueryMessage.decode bytes).map fun (message, rest) => (.limitQueryMessage message, rest)
  else if tag = 121 then (LimitResponseMessage.decode bytes).map fun (message, rest) => (.limitResponseMessage message, rest)
  else if tag = 200 then (InstrumentListRequestMessage.decode bytes).map fun (message, rest) => (.instrumentListRequestMessage message, rest)
  else if tag = 201 then (InstrumentListMessage.decode bytes).map fun (message, rest) => (.instrumentListMessage message, rest)
  else if tag = 202 then (MarketDataRequestMessage.decode bytes).map fun (message, rest) => (.marketDataRequestMessage message, rest)
  else if tag = 203 then (MarketDataRequestRejectMessage.decode bytes).map fun (message, rest) => (.marketDataRequestRejectMessage message, rest)
  else if tag = 204 then (MarketDataSnapshotMessage.decode bytes).map fun (message, rest) => (.marketDataSnapshotMessage message, rest)
  else if tag = 205 then (MarketDataIncrementalTradeMessage.decode bytes).map fun (message, rest) => (.marketDataIncrementalTradeMessage message, rest)
  else if tag = 206 then (MarketDataIncrementalBookTickerMessage.decode bytes).map fun (message, rest) => (.marketDataIncrementalBookTickerMessage message, rest)
  else if tag = 207 then (MarketDataIncrementalDepthMessage.decode bytes).map fun (message, rest) => (.marketDataIncrementalDepthMessage message, rest)
  else if tag = 20100 then (NewsMessage.decode bytes).map fun (message, rest) => (.newsMessage message, rest)
  else none

@[simp] theorem decode_encode (message : Payload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end Payload

/-- Message -/
structure Message where
  encodingType : BitVec 16
  blockLength : BitVec 16
  schemaId : BitVec 16
  version : BitVec 16
  seqNum : BitVec 32
  sendingTime : BitVec 64
  payload : Payload
  deriving DecidableEq, Repr

namespace Message

def encodeBody (message : Message) : List UInt8 :=
  encodeUIntLE 2 message.encodingType
    ++ (encodeUIntLE 2 message.blockLength
    ++ (encodeUIntLE 2 (Payload.tag message.payload)
    ++ (encodeUIntLE 2 message.schemaId
    ++ (encodeUIntLE 2 message.version
    ++ (encodeUIntLE 4 message.seqNum
    ++ (encodeUIntLE 8 message.sendingTime
    ++ (Payload.encode message.payload)))))))

def decodeBody (bytes : List UInt8) : Option (Message × List UInt8) := do
  let (encodingType, bytes) ← decodeUIntLE 2 bytes
  let (blockLength, bytes) ← decodeUIntLE 2 bytes
  let (templateId, bytes) ← decodeUIntLE 2 bytes
  let (schemaId, bytes) ← decodeUIntLE 2 bytes
  let (version, bytes) ← decodeUIntLE 2 bytes
  let (seqNum, bytes) ← decodeUIntLE 4 bytes
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  let (payload, bytes) ← Payload.decode templateId bytes
  pure ({ encodingType, blockLength, schemaId, version, seqNum, sendingTime, payload }, bytes)

theorem decodeBody_encodeBody (message : Message) (rest : List UInt8) :
    decodeBody (encodeBody message ++ rest) = some (message, rest) := by
  unfold decodeBody encodeBody
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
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

/-- Size rule: Message Length counts the bytes after it plus 4, so it is written from the body; the body has no bound the prefix must fit, so it is read by its content and the prefix is not checked -/
def encode (message : Message) : List UInt8 :=
  encodeUIntLE 4 (BitVec.ofNat (8 * 4) ((encodeBody message).length + 4)) ++ encodeBody message

def decode (bytes : List UInt8) : Option (Message × List UInt8) := do
  let (_, bytes) ← decodeUIntLE 4 bytes
  decodeBody bytes

@[simp] theorem decode_encode (message : Message) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  exact decodeBody_encodeBody message rest

theorem encode_length_pos (message : Message) : (encode message).length > 0 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]
  omega

end Message

/-- Packet -/
structure Packet where
  message : List Message
  deriving DecidableEq, Repr

namespace Packet

def encode (message : Packet) : List UInt8 :=
  encodeMany Message.encode message.message

def decode (bytes : List UInt8) : Option Packet := do
  let message ← decodeAll Message.decode bytes.length bytes
  pure { message }

theorem decode_encode (message : Packet) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeAll_encodeMany Message.encode Message.decode Message.decode_encode Message.encode_length_pos message.message _ (encodeMany_length_ge Message.encode Message.encode_length_pos message.message), some_bind]
  rfl

end Packet

end Omi.BinanceBinancespotFixapiSbeV12
