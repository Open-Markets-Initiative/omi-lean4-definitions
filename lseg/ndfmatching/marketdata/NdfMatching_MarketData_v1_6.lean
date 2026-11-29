import Wire

/-!
# London Stock Exchange Market Data v1.6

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

namespace Omi.LsegNdfmatchingMarketdataSbeV16

/-- Message Type: one byte code -/
def MessageType.codes : List UInt8 :=
  [0x4E, 0x4F, 0x50, 0x45, 0x46, 0x47, 0x54, 0x48, 0x41, 0x43, 0x42]

inductive MessageType where
  | negotiate -- Negotiate
  | negotiationResponse -- Negotiation Response
  | negotiationReject -- Negotiation Reject
  | establish -- Establish
  | establishmentAck -- Establishment Ack
  | establishmentReject -- Establishment Reject
  | terminate -- Terminate
  | unsequencedHeartbeat -- Unsequenced Heartbeat
  | topic -- Topic
  | context -- Context
  | finishedSending -- Finished Sending
  | unlisted (byte : { byte : UInt8 // byte ∉ MessageType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MessageType

def toByte : MessageType → UInt8
  | .negotiate => 0x4E
  | .negotiationResponse => 0x4F
  | .negotiationReject => 0x50
  | .establish => 0x45
  | .establishmentAck => 0x46
  | .establishmentReject => 0x47
  | .terminate => 0x54
  | .unsequencedHeartbeat => 0x48
  | .topic => 0x41
  | .context => 0x43
  | .finishedSending => 0x42
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MessageType :=
  if byte = 0x4E then .negotiate
  else if byte = 0x4F then .negotiationResponse
  else if byte = 0x50 then .negotiationReject
  else if byte = 0x45 then .establish
  else if byte = 0x46 then .establishmentAck
  else if byte = 0x47 then .establishmentReject
  else if byte = 0x54 then .terminate
  else if byte = 0x48 then .unsequencedHeartbeat
  else if byte = 0x41 then .topic
  else if byte = 0x43 then .context
  else .finishedSending

def ofByte (byte : UInt8) : MessageType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MessageType) : ofByte value.toByte = value := by
  cases value with
  | negotiate => decide
  | negotiationResponse => decide
  | negotiationReject => decide
  | establish => decide
  | establishmentAck => decide
  | establishmentReject => decide
  | terminate => decide
  | unsequencedHeartbeat => decide
  | topic => decide
  | context => decide
  | finishedSending => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MessageType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MessageType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MessageType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MessageType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MessageType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MessageType

/-- Flow: one byte code -/
def Flow.codes : List UInt8 :=
  [0x52, 0x55, 0x49, 0x4E]

inductive Flow where
  | recoverable -- Recoverable
  | unsequenced -- Unsequenced
  | idempotent -- Idempotent
  | none_ -- None
  | unlisted (byte : { byte : UInt8 // byte ∉ Flow.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace Flow

def toByte : Flow → UInt8
  | .recoverable => 0x52
  | .unsequenced => 0x55
  | .idempotent => 0x49
  | .none_ => 0x4E
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : Flow :=
  if byte = 0x52 then .recoverable
  else if byte = 0x55 then .unsequenced
  else if byte = 0x49 then .idempotent
  else .none_

def ofByte (byte : UInt8) : Flow :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : Flow) : ofByte value.toByte = value := by
  cases value with
  | recoverable => decide
  | unsequenced => decide
  | idempotent => decide
  | none_ => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : Flow) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (Flow × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : Flow) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : Flow) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : Flow) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end Flow

/-- Reject Code: one byte code -/
def RejectCode.codes : List UInt8 :=
  [0x42, 0x43, 0x44, 0x45, 0x46, 0x4B, 0x4E, 0x55]

inductive RejectCode where
  | sessionBlocked -- Session Blocked
  | credentials -- Credentials
  | duplicateId -- Duplicate Id
  | alreadyEstablished -- Already Established
  | flowTypeNotSupported -- Flow Type Not Supported
  | keepaliveInterval -- Keepalive Interval
  | unnegotiated -- Unnegotiated
  | unspecified -- Unspecified
  | unlisted (byte : { byte : UInt8 // byte ∉ RejectCode.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace RejectCode

def toByte : RejectCode → UInt8
  | .sessionBlocked => 0x42
  | .credentials => 0x43
  | .duplicateId => 0x44
  | .alreadyEstablished => 0x45
  | .flowTypeNotSupported => 0x46
  | .keepaliveInterval => 0x4B
  | .unnegotiated => 0x4E
  | .unspecified => 0x55
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : RejectCode :=
  if byte = 0x42 then .sessionBlocked
  else if byte = 0x43 then .credentials
  else if byte = 0x44 then .duplicateId
  else if byte = 0x45 then .alreadyEstablished
  else if byte = 0x46 then .flowTypeNotSupported
  else if byte = 0x4B then .keepaliveInterval
  else if byte = 0x4E then .unnegotiated
  else .unspecified

def ofByte (byte : UInt8) : RejectCode :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : RejectCode) : ofByte value.toByte = value := by
  cases value with
  | sessionBlocked => decide
  | credentials => decide
  | duplicateId => decide
  | alreadyEstablished => decide
  | flowTypeNotSupported => decide
  | keepaliveInterval => decide
  | unnegotiated => decide
  | unspecified => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : RejectCode) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (RejectCode × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : RejectCode) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : RejectCode) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : RejectCode) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end RejectCode

/-- Termination Code: one byte code -/
def TerminationCode.codes : List UInt8 :=
  [0x46, 0x55, 0x4F, 0x52]

inductive TerminationCode where
  | finished -- Finished
  | unspecifiedError -- Unspecified Error
  | reRequestOutOfBounds -- Re Request Out Of Bounds
  | reRequestInProgress -- Re Request In Progress
  | unlisted (byte : { byte : UInt8 // byte ∉ TerminationCode.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TerminationCode

def toByte : TerminationCode → UInt8
  | .finished => 0x46
  | .unspecifiedError => 0x55
  | .reRequestOutOfBounds => 0x4F
  | .reRequestInProgress => 0x52
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TerminationCode :=
  if byte = 0x46 then .finished
  else if byte = 0x55 then .unspecifiedError
  else if byte = 0x4F then .reRequestOutOfBounds
  else .reRequestInProgress

def ofByte (byte : UInt8) : TerminationCode :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TerminationCode) : ofByte value.toByte = value := by
  cases value with
  | finished => decide
  | unspecifiedError => decide
  | reRequestOutOfBounds => decide
  | reRequestInProgress => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TerminationCode) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TerminationCode × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TerminationCode) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TerminationCode) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TerminationCode) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TerminationCode

/-- Subscription Request Type Subscription Request Type Enum Sec Def: one byte code -/
def SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef.codes : List UInt8 :=
  [0x30, 0x31, 0x32]

inductive SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef where
  | snapshot -- Snapshot
  | update -- Update
  | unsubscribe -- Unsubscribe
  | unlisted (byte : { byte : UInt8 // byte ∉ SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef

def toByte : SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef → UInt8
  | .snapshot => 0x30
  | .update => 0x31
  | .unsubscribe => 0x32
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef :=
  if byte = 0x30 then .snapshot
  else if byte = 0x31 then .update
  else .unsubscribe

def ofByte (byte : UInt8) : SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef) : ofByte value.toByte = value := by
  cases value with
  | snapshot => decide
  | update => decide
  | unsubscribe => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef

/-- Security Request Type: one byte code -/
def SecurityRequestType.codes : List UInt8 :=
  [0x38]

inductive SecurityRequestType where
  | allsecurities -- Allsecurities
  | unlisted (byte : { byte : UInt8 // byte ∉ SecurityRequestType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SecurityRequestType

def toByte : SecurityRequestType → UInt8
  | .allsecurities => 0x38
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (_ : UInt8) : SecurityRequestType :=
  .allsecurities

def ofByte (byte : UInt8) : SecurityRequestType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SecurityRequestType) : ofByte value.toByte = value := by
  cases value with
  | allsecurities => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SecurityRequestType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SecurityRequestType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SecurityRequestType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SecurityRequestType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SecurityRequestType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SecurityRequestType

/-- Subscription Request Type Subscription Request Type Enum: one byte code -/
def SubscriptionRequestTypeSubscriptionRequestTypeEnum.codes : List UInt8 :=
  [0x30, 0x31, 0x32]

inductive SubscriptionRequestTypeSubscriptionRequestTypeEnum where
  | snapshot -- Snapshot
  | subscribe -- Subscribe
  | unsubscribe -- Unsubscribe
  | unlisted (byte : { byte : UInt8 // byte ∉ SubscriptionRequestTypeSubscriptionRequestTypeEnum.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SubscriptionRequestTypeSubscriptionRequestTypeEnum

def toByte : SubscriptionRequestTypeSubscriptionRequestTypeEnum → UInt8
  | .snapshot => 0x30
  | .subscribe => 0x31
  | .unsubscribe => 0x32
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : SubscriptionRequestTypeSubscriptionRequestTypeEnum :=
  if byte = 0x30 then .snapshot
  else if byte = 0x31 then .subscribe
  else .unsubscribe

def ofByte (byte : UInt8) : SubscriptionRequestTypeSubscriptionRequestTypeEnum :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SubscriptionRequestTypeSubscriptionRequestTypeEnum) : ofByte value.toByte = value := by
  cases value with
  | snapshot => decide
  | subscribe => decide
  | unsubscribe => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SubscriptionRequestTypeSubscriptionRequestTypeEnum) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SubscriptionRequestTypeSubscriptionRequestTypeEnum × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SubscriptionRequestTypeSubscriptionRequestTypeEnum) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SubscriptionRequestTypeSubscriptionRequestTypeEnum) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SubscriptionRequestTypeSubscriptionRequestTypeEnum) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SubscriptionRequestTypeSubscriptionRequestTypeEnum

/-- Md Entry Type Optional: one byte code -/
def MdEntryTypeOptional.codes : List UInt8 :=
  [0x30, 0x31, 0x32, 0x34, 0x35, 0x37, 0x38, 0x39, 0x67, 0x4A]

inductive MdEntryTypeOptional where
  | bid -- Bid
  | offer -- Offer
  | trade -- Trade
  | openingPrice -- Opening Price
  | closingPrice -- Closing Price
  | highPrice -- High Price
  | lowPrice -- Low Price
  | vwap -- Vwap
  | lastTradedPrice -- Last Traded Price
  | nullMarket -- Null Market
  | unlisted (byte : { byte : UInt8 // byte ∉ MdEntryTypeOptional.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MdEntryTypeOptional

def toByte : MdEntryTypeOptional → UInt8
  | .bid => 0x30
  | .offer => 0x31
  | .trade => 0x32
  | .openingPrice => 0x34
  | .closingPrice => 0x35
  | .highPrice => 0x37
  | .lowPrice => 0x38
  | .vwap => 0x39
  | .lastTradedPrice => 0x67
  | .nullMarket => 0x4A
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MdEntryTypeOptional :=
  if byte = 0x30 then .bid
  else if byte = 0x31 then .offer
  else if byte = 0x32 then .trade
  else if byte = 0x34 then .openingPrice
  else if byte = 0x35 then .closingPrice
  else if byte = 0x37 then .highPrice
  else if byte = 0x38 then .lowPrice
  else if byte = 0x39 then .vwap
  else if byte = 0x67 then .lastTradedPrice
  else .nullMarket

def ofByte (byte : UInt8) : MdEntryTypeOptional :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MdEntryTypeOptional) : ofByte value.toByte = value := by
  cases value with
  | bid => decide
  | offer => decide
  | trade => decide
  | openingPrice => decide
  | closingPrice => decide
  | highPrice => decide
  | lowPrice => decide
  | vwap => decide
  | lastTradedPrice => decide
  | nullMarket => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MdEntryTypeOptional) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MdEntryTypeOptional × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MdEntryTypeOptional) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MdEntryTypeOptional) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MdEntryTypeOptional) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MdEntryTypeOptional

/-- Security Status: one byte code -/
def SecurityStatus.codes : List UInt8 :=
  [0x31, 0x32, 0x38, 0x39]

inductive SecurityStatus where
  | active -- Active
  | inactive -- Inactive
  | halted -- Halted
  | suspended -- Suspended
  | unlisted (byte : { byte : UInt8 // byte ∉ SecurityStatus.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SecurityStatus

def toByte : SecurityStatus → UInt8
  | .active => 0x31
  | .inactive => 0x32
  | .halted => 0x38
  | .suspended => 0x39
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : SecurityStatus :=
  if byte = 0x31 then .active
  else if byte = 0x32 then .inactive
  else if byte = 0x38 then .halted
  else .suspended

def ofByte (byte : UInt8) : SecurityStatus :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SecurityStatus) : ofByte value.toByte = value := by
  cases value with
  | active => decide
  | inactive => decide
  | halted => decide
  | suspended => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SecurityStatus) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SecurityStatus × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SecurityStatus) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SecurityStatus) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SecurityStatus) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SecurityStatus

/-- Security Response Type: one byte code -/
def SecurityResponseType.codes : List UInt8 :=
  [0x31, 0x32, 0x33, 0x35]

inductive SecurityResponseType where
  | snapshot -- Snapshot
  | update -- Update
  | bufferedUpdate -- Buffered Update
  | rejection -- Rejection
  | unlisted (byte : { byte : UInt8 // byte ∉ SecurityResponseType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SecurityResponseType

def toByte : SecurityResponseType → UInt8
  | .snapshot => 0x31
  | .update => 0x32
  | .bufferedUpdate => 0x33
  | .rejection => 0x35
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : SecurityResponseType :=
  if byte = 0x31 then .snapshot
  else if byte = 0x32 then .update
  else if byte = 0x33 then .bufferedUpdate
  else .rejection

def ofByte (byte : UInt8) : SecurityResponseType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SecurityResponseType) : ofByte value.toByte = value := by
  cases value with
  | snapshot => decide
  | update => decide
  | bufferedUpdate => decide
  | rejection => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SecurityResponseType) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SecurityResponseType × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SecurityResponseType) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SecurityResponseType) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SecurityResponseType) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SecurityResponseType

/-- Security Reject Reason: one byte code -/
def SecurityRejectReason.codes : List UInt8 :=
  [0x31, 0x32, 0x33, 0x34, 0x35]

inductive SecurityRejectReason where
  | marketDataSubscriptionAlreadyRequested -- Market Data Subscription Already Requested
  | securityDefinitionSubscriptionAlreadyActive -- Security Definition Subscription Already Active
  | inexistentSecurityDefinitionSubscription -- Inexistent Security Definition Subscription
  | incorrectSubscriptionRequestType -- Incorrect Subscription Request Type
  | incorrectSecurityRequestType -- Incorrect Security Request Type
  | unlisted (byte : { byte : UInt8 // byte ∉ SecurityRejectReason.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SecurityRejectReason

def toByte : SecurityRejectReason → UInt8
  | .marketDataSubscriptionAlreadyRequested => 0x31
  | .securityDefinitionSubscriptionAlreadyActive => 0x32
  | .inexistentSecurityDefinitionSubscription => 0x33
  | .incorrectSubscriptionRequestType => 0x34
  | .incorrectSecurityRequestType => 0x35
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : SecurityRejectReason :=
  if byte = 0x31 then .marketDataSubscriptionAlreadyRequested
  else if byte = 0x32 then .securityDefinitionSubscriptionAlreadyActive
  else if byte = 0x33 then .inexistentSecurityDefinitionSubscription
  else if byte = 0x34 then .incorrectSubscriptionRequestType
  else .incorrectSecurityRequestType

def ofByte (byte : UInt8) : SecurityRejectReason :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SecurityRejectReason) : ofByte value.toByte = value := by
  cases value with
  | marketDataSubscriptionAlreadyRequested => decide
  | securityDefinitionSubscriptionAlreadyActive => decide
  | inexistentSecurityDefinitionSubscription => decide
  | incorrectSubscriptionRequestType => decide
  | incorrectSecurityRequestType => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SecurityRejectReason) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SecurityRejectReason × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SecurityRejectReason) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SecurityRejectReason) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SecurityRejectReason) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SecurityRejectReason

/-- Security Alt Id Source: one byte code -/
def SecurityAltIdSource.codes : List UInt8 :=
  [0x34, 0x38]

inductive SecurityAltIdSource where
  | isin -- Isin
  | instrumentidentifier -- Instrumentidentifier
  | unlisted (byte : { byte : UInt8 // byte ∉ SecurityAltIdSource.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace SecurityAltIdSource

def toByte : SecurityAltIdSource → UInt8
  | .isin => 0x34
  | .instrumentidentifier => 0x38
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : SecurityAltIdSource :=
  if byte = 0x34 then .isin
  else .instrumentidentifier

def ofByte (byte : UInt8) : SecurityAltIdSource :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : SecurityAltIdSource) : ofByte value.toByte = value := by
  cases value with
  | isin => decide
  | instrumentidentifier => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : SecurityAltIdSource) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (SecurityAltIdSource × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : SecurityAltIdSource) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : SecurityAltIdSource) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : SecurityAltIdSource) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end SecurityAltIdSource

/-- Leg Security Id Source: one byte code -/
def LegSecurityIdSource.codes : List UInt8 :=
  [0x34]

inductive LegSecurityIdSource where
  | isin -- Isin
  | unlisted (byte : { byte : UInt8 // byte ∉ LegSecurityIdSource.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace LegSecurityIdSource

def toByte : LegSecurityIdSource → UInt8
  | .isin => 0x34
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (_ : UInt8) : LegSecurityIdSource :=
  .isin

def ofByte (byte : UInt8) : LegSecurityIdSource :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : LegSecurityIdSource) : ofByte value.toByte = value := by
  cases value with
  | isin => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : LegSecurityIdSource) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (LegSecurityIdSource × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : LegSecurityIdSource) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : LegSecurityIdSource) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : LegSecurityIdSource) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end LegSecurityIdSource

/-- Md Entry Type: one byte code -/
def MdEntryType.codes : List UInt8 :=
  [0x30, 0x31, 0x32, 0x34, 0x35, 0x37, 0x38, 0x39, 0x67, 0x4A]

inductive MdEntryType where
  | bid -- Bid
  | offer -- Offer
  | trade -- Trade
  | openingPrice -- Opening Price
  | closingPrice -- Closing Price
  | highPrice -- High Price
  | lowPrice -- Low Price
  | vwap -- Vwap
  | lastTradedPrice -- Last Traded Price
  | nullMarket -- Null Market
  | unlisted (byte : { byte : UInt8 // byte ∉ MdEntryType.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MdEntryType

def toByte : MdEntryType → UInt8
  | .bid => 0x30
  | .offer => 0x31
  | .trade => 0x32
  | .openingPrice => 0x34
  | .closingPrice => 0x35
  | .highPrice => 0x37
  | .lowPrice => 0x38
  | .vwap => 0x39
  | .lastTradedPrice => 0x67
  | .nullMarket => 0x4A
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MdEntryType :=
  if byte = 0x30 then .bid
  else if byte = 0x31 then .offer
  else if byte = 0x32 then .trade
  else if byte = 0x34 then .openingPrice
  else if byte = 0x35 then .closingPrice
  else if byte = 0x37 then .highPrice
  else if byte = 0x38 then .lowPrice
  else if byte = 0x39 then .vwap
  else if byte = 0x67 then .lastTradedPrice
  else .nullMarket

def ofByte (byte : UInt8) : MdEntryType :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MdEntryType) : ofByte value.toByte = value := by
  cases value with
  | bid => decide
  | offer => decide
  | trade => decide
  | openingPrice => decide
  | closingPrice => decide
  | highPrice => decide
  | lowPrice => decide
  | vwap => decide
  | lastTradedPrice => decide
  | nullMarket => decide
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

/-- Aggressor Side: one byte code -/
def AggressorSide.codes : List UInt8 :=
  [0x31, 0x32]

inductive AggressorSide where
  | buyer -- Buyer
  | seller -- Seller
  | unlisted (byte : { byte : UInt8 // byte ∉ AggressorSide.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace AggressorSide

def toByte : AggressorSide → UInt8
  | .buyer => 0x31
  | .seller => 0x32
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : AggressorSide :=
  if byte = 0x31 then .buyer
  else .seller

def ofByte (byte : UInt8) : AggressorSide :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : AggressorSide) : ofByte value.toByte = value := by
  cases value with
  | buyer => decide
  | seller => decide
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

/-- Party Id Source: one byte code -/
def PartyIdSource.codes : List UInt8 :=
  [0x44]

inductive PartyIdSource where
  | proprietaryCustomcode -- Proprietary Customcode
  | unlisted (byte : { byte : UInt8 // byte ∉ PartyIdSource.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace PartyIdSource

def toByte : PartyIdSource → UInt8
  | .proprietaryCustomcode => 0x44
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (_ : UInt8) : PartyIdSource :=
  .proprietaryCustomcode

def ofByte (byte : UInt8) : PartyIdSource :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : PartyIdSource) : ofByte value.toByte = value := by
  cases value with
  | proprietaryCustomcode => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : PartyIdSource) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (PartyIdSource × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : PartyIdSource) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : PartyIdSource) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : PartyIdSource) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end PartyIdSource

/-- Md Update Action: one byte code -/
def MdUpdateAction.codes : List UInt8 :=
  [0x30, 0x31, 0x32]

inductive MdUpdateAction where
  | new -- New
  | change -- Change
  | delete -- Delete
  | unlisted (byte : { byte : UInt8 // byte ∉ MdUpdateAction.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace MdUpdateAction

def toByte : MdUpdateAction → UInt8
  | .new => 0x30
  | .change => 0x31
  | .delete => 0x32
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : MdUpdateAction :=
  if byte = 0x30 then .new
  else if byte = 0x31 then .change
  else .delete

def ofByte (byte : UInt8) : MdUpdateAction :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : MdUpdateAction) : ofByte value.toByte = value := by
  cases value with
  | new => decide
  | change => decide
  | delete => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : MdUpdateAction) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (MdUpdateAction × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : MdUpdateAction) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : MdUpdateAction) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : MdUpdateAction) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end MdUpdateAction

/-- Credentials: 41 bytes -/
structure Credentials where
  userName : Alpha 11
  password : Alpha 15
  newPassword : Alpha 15
  deriving DecidableEq, Repr

namespace Credentials

def encode (message : Credentials) : List UInt8 :=
  Alpha.encode message.userName
    ++ (Alpha.encode message.password
    ++ (Alpha.encode message.newPassword))

def decode (bytes : List UInt8) : Option (Credentials × List UInt8) := do
  let (userName, bytes) ← Alpha.decode 11 bytes
  let (password, bytes) ← Alpha.decode 15 bytes
  let (newPassword, bytes) ← Alpha.decode 15 bytes
  pure ({ userName, password, newPassword }, bytes)

@[simp] theorem encode_length (message : Credentials) : (encode message).length = 41 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length]

theorem encode_length_pos (message : Credentials) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Credentials) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end Credentials

/-- Negotiate Message: 71 bytes -/
structure NegotiateMessage where
  messageType : MessageType
  sessionId : Alpha 20
  timestamp : BitVec 64
  flow : Flow
  credentials : Credentials
  deriving DecidableEq, Repr

namespace NegotiateMessage

def encode (message : NegotiateMessage) : List UInt8 :=
  MessageType.encode message.messageType
    ++ (Alpha.encode message.sessionId
    ++ (encodeUInt 8 message.timestamp
    ++ (Flow.encode message.flow
    ++ (Credentials.encode message.credentials))))

def decode (bytes : List UInt8) : Option (NegotiateMessage × List UInt8) := do
  let (messageType, bytes) ← MessageType.decode bytes
  let (sessionId, bytes) ← Alpha.decode 20 bytes
  let (timestamp, bytes) ← decodeUInt 8 bytes
  let (flow, bytes) ← Flow.decode bytes
  let (credentials, bytes) ← Credentials.decode bytes
  pure ({ messageType, sessionId, timestamp, flow, credentials }, bytes)

@[simp] theorem encode_length (message : NegotiateMessage) : (encode message).length = 71 := by
  unfold encode
  simp only [List.length_append, MessageType.encode_length, Alpha.encode_length, encodeUInt_length, Flow.encode_length, Credentials.encode_length]

theorem encode_length_pos (message : NegotiateMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : NegotiateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MessageType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Flow.decode_encode, some_bind]
  dsimp only
  rw [Credentials.decode_encode, some_bind]
  rfl

end NegotiateMessage

/-- Establish Message: 33 bytes -/
structure EstablishMessage where
  messageType : MessageType
  sessionId : Alpha 20
  timestamp : BitVec 64
  keepAliveInterval : BitVec 32
  deriving DecidableEq, Repr

namespace EstablishMessage

def encode (message : EstablishMessage) : List UInt8 :=
  MessageType.encode message.messageType
    ++ (Alpha.encode message.sessionId
    ++ (encodeUInt 8 message.timestamp
    ++ (encodeUInt 4 message.keepAliveInterval)))

def decode (bytes : List UInt8) : Option (EstablishMessage × List UInt8) := do
  let (messageType, bytes) ← MessageType.decode bytes
  let (sessionId, bytes) ← Alpha.decode 20 bytes
  let (timestamp, bytes) ← decodeUInt 8 bytes
  let (keepAliveInterval, bytes) ← decodeUInt 4 bytes
  pure ({ messageType, sessionId, timestamp, keepAliveInterval }, bytes)

@[simp] theorem encode_length (message : EstablishMessage) : (encode message).length = 33 := by
  unfold encode
  simp only [List.length_append, MessageType.encode_length, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : EstablishMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : EstablishMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MessageType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end EstablishMessage

/-- Reason -/
structure Reason where
  reasonData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace Reason

def encode (message : Reason) : List UInt8 :=
  encodeUInt 2 (BitVec.ofNat (8 * 2) message.reasonData.val.length)
    ++ (encodeMany Byte.encode message.reasonData.val)

def decode (bytes : List UInt8) : Option (Reason × List UInt8) := do
  let (reasonLength, bytes) ← decodeUInt 2 bytes
  let (reasonData_, bytes) ← decodeMany Byte.decode reasonLength.toNat bytes
  if fits_reasonData : reasonData_.length < 256 ^ 2 then
    pure ({ reasonData := ⟨reasonData_, fits_reasonData⟩ }, bytes)
  else none

theorem encode_length_pos (message : Reason) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : Reason) : (encode message).length ≤ 65537 := by
  have bound_reasonData := message.reasonData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : Reason) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.reasonData.length_lt]
  rfl

end Reason

/-- Session Reject Message -/
structure SessionRejectMessage where
  messageType : MessageType
  sessionId : Alpha 20
  timestamp : BitVec 64
  rejectCode : RejectCode
  reason : Reason
  deriving DecidableEq, Repr

namespace SessionRejectMessage

def encode (message : SessionRejectMessage) : List UInt8 :=
  MessageType.encode message.messageType
    ++ (Alpha.encode message.sessionId
    ++ (encodeUInt 8 message.timestamp
    ++ (RejectCode.encode message.rejectCode
    ++ (Reason.encode message.reason))))

def decode (bytes : List UInt8) : Option (SessionRejectMessage × List UInt8) := do
  let (messageType, bytes) ← MessageType.decode bytes
  let (sessionId, bytes) ← Alpha.decode 20 bytes
  let (timestamp, bytes) ← decodeUInt 8 bytes
  let (rejectCode, bytes) ← RejectCode.decode bytes
  let (reason, bytes) ← Reason.decode bytes
  pure ({ messageType, sessionId, timestamp, rejectCode, reason }, bytes)

theorem encode_length_pos (message : SessionRejectMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [MessageType.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SessionRejectMessage) : (encode message).length ≤ 65567 := by
  have bound_reason := Reason.encode_length_le message.reason
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, MessageType.encode_length, Alpha.encode_length, encodeUInt_length, RejectCode.encode_length]
  omega

@[simp] theorem decode_encode (message : SessionRejectMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MessageType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, RejectCode.decode_encode, some_bind]
  dsimp only
  rw [Reason.decode_encode, some_bind]
  rfl

end SessionRejectMessage

/-- Terminate Message -/
structure TerminateMessage where
  messageType : MessageType
  sessionId : Alpha 20
  terminationCode : TerminationCode
  reason : Reason
  deriving DecidableEq, Repr

namespace TerminateMessage

def encode (message : TerminateMessage) : List UInt8 :=
  MessageType.encode message.messageType
    ++ (Alpha.encode message.sessionId
    ++ (TerminationCode.encode message.terminationCode
    ++ (Reason.encode message.reason)))

def decode (bytes : List UInt8) : Option (TerminateMessage × List UInt8) := do
  let (messageType, bytes) ← MessageType.decode bytes
  let (sessionId, bytes) ← Alpha.decode 20 bytes
  let (terminationCode, bytes) ← TerminationCode.decode bytes
  let (reason, bytes) ← Reason.decode bytes
  pure ({ messageType, sessionId, terminationCode, reason }, bytes)

theorem encode_length_pos (message : TerminateMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [MessageType.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : TerminateMessage) : (encode message).length ≤ 65559 := by
  have bound_reason := Reason.encode_length_le message.reason
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, MessageType.encode_length, Alpha.encode_length, TerminationCode.encode_length]
  omega

@[simp] theorem decode_encode (message : TerminateMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MessageType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TerminationCode.decode_encode, some_bind]
  dsimp only
  rw [Reason.decode_encode, some_bind]
  rfl

end TerminateMessage

/-- Heartbeat Message: 1 bytes -/
structure HeartbeatMessage where
  messageType : MessageType
  deriving DecidableEq, Repr

namespace HeartbeatMessage

def encode (message : HeartbeatMessage) : List UInt8 :=
  MessageType.encode message.messageType

def decode (bytes : List UInt8) : Option (HeartbeatMessage × List UInt8) := do
  let (messageType, bytes) ← MessageType.decode bytes
  pure ({ messageType }, bytes)

@[simp] theorem encode_length (message : HeartbeatMessage) : (encode message).length = 1 := by
  unfold encode
  simp only [MessageType.encode_length]

theorem encode_length_pos (message : HeartbeatMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : HeartbeatMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [MessageType.decode_encode, some_bind]
  rfl

end HeartbeatMessage

/-- Classification: 2 bytes -/
structure Classification where
  mdPartitionId : BitVec 8
  mdInstanceId : BitVec 8
  deriving DecidableEq, Repr

namespace Classification

def encode (message : Classification) : List UInt8 :=
  encodeUInt 1 message.mdPartitionId
    ++ (encodeUInt 1 message.mdInstanceId)

def decode (bytes : List UInt8) : Option (Classification × List UInt8) := do
  let (mdPartitionId, bytes) ← decodeUInt 1 bytes
  let (mdInstanceId, bytes) ← decodeUInt 1 bytes
  pure ({ mdPartitionId, mdInstanceId }, bytes)

@[simp] theorem encode_length (message : Classification) : (encode message).length = 2 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]

theorem encode_length_pos (message : Classification) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Classification) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end Classification

/-- Topic Message: 24 bytes -/
structure TopicMessage where
  messageType : MessageType
  sessionId : Alpha 20
  flow : Flow
  classification : Classification
  deriving DecidableEq, Repr

namespace TopicMessage

def encode (message : TopicMessage) : List UInt8 :=
  MessageType.encode message.messageType
    ++ (Alpha.encode message.sessionId
    ++ (Flow.encode message.flow
    ++ (Classification.encode message.classification)))

def decode (bytes : List UInt8) : Option (TopicMessage × List UInt8) := do
  let (messageType, bytes) ← MessageType.decode bytes
  let (sessionId, bytes) ← Alpha.decode 20 bytes
  let (flow, bytes) ← Flow.decode bytes
  let (classification, bytes) ← Classification.decode bytes
  pure ({ messageType, sessionId, flow, classification }, bytes)

@[simp] theorem encode_length (message : TopicMessage) : (encode message).length = 24 := by
  unfold encode
  simp only [List.length_append, MessageType.encode_length, Alpha.encode_length, Flow.encode_length, Classification.encode_length]

theorem encode_length_pos (message : TopicMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TopicMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MessageType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Flow.decode_encode, some_bind]
  dsimp only
  rw [Classification.decode_encode, some_bind]
  rfl

end TopicMessage

/-- Context Message: 29 bytes -/
structure ContextMessage where
  messageType : MessageType
  sessionId : Alpha 20
  nextSeqNo : BitVec 64
  deriving DecidableEq, Repr

namespace ContextMessage

def encode (message : ContextMessage) : List UInt8 :=
  MessageType.encode message.messageType
    ++ (Alpha.encode message.sessionId
    ++ (encodeUInt 8 message.nextSeqNo))

def decode (bytes : List UInt8) : Option (ContextMessage × List UInt8) := do
  let (messageType, bytes) ← MessageType.decode bytes
  let (sessionId, bytes) ← Alpha.decode 20 bytes
  let (nextSeqNo, bytes) ← decodeUInt 8 bytes
  pure ({ messageType, sessionId, nextSeqNo }, bytes)

@[simp] theorem encode_length (message : ContextMessage) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, MessageType.encode_length, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : ContextMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ContextMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MessageType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end ContextMessage

/-- Finished Sending Message: 29 bytes -/
structure FinishedSendingMessage where
  messageType : MessageType
  sessionId : Alpha 20
  lastSeqNo : BitVec 64
  deriving DecidableEq, Repr

namespace FinishedSendingMessage

def encode (message : FinishedSendingMessage) : List UInt8 :=
  MessageType.encode message.messageType
    ++ (Alpha.encode message.sessionId
    ++ (encodeUInt 8 message.lastSeqNo))

def decode (bytes : List UInt8) : Option (FinishedSendingMessage × List UInt8) := do
  let (messageType, bytes) ← MessageType.decode bytes
  let (sessionId, bytes) ← Alpha.decode 20 bytes
  let (lastSeqNo, bytes) ← decodeUInt 8 bytes
  pure ({ messageType, sessionId, lastSeqNo }, bytes)

@[simp] theorem encode_length (message : FinishedSendingMessage) : (encode message).length = 29 := by
  unfold encode
  simp only [List.length_append, MessageType.encode_length, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : FinishedSendingMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : FinishedSendingMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MessageType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end FinishedSendingMessage

/-- Security Definition Request Message: 10 bytes -/
structure SecurityDefinitionRequestMessage where
  securityReqId : Alpha 8
  subscriptionRequestTypeSubscriptionRequestTypeEnumSecDef : SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef
  securityRequestType : SecurityRequestType
  deriving DecidableEq, Repr

namespace SecurityDefinitionRequestMessage

def encode (message : SecurityDefinitionRequestMessage) : List UInt8 :=
  Alpha.encode message.securityReqId
    ++ (SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef.encode message.subscriptionRequestTypeSubscriptionRequestTypeEnumSecDef
    ++ (SecurityRequestType.encode message.securityRequestType))

def decode (bytes : List UInt8) : Option (SecurityDefinitionRequestMessage × List UInt8) := do
  let (securityReqId, bytes) ← Alpha.decode 8 bytes
  let (subscriptionRequestTypeSubscriptionRequestTypeEnumSecDef, bytes) ← SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef.decode bytes
  let (securityRequestType, bytes) ← SecurityRequestType.decode bytes
  pure ({ securityReqId, subscriptionRequestTypeSubscriptionRequestTypeEnumSecDef, securityRequestType }, bytes)

@[simp] theorem encode_length (message : SecurityDefinitionRequestMessage) : (encode message).length = 10 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef.encode_length, SecurityRequestType.encode_length]

theorem encode_length_pos (message : SecurityDefinitionRequestMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityDefinitionRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SubscriptionRequestTypeSubscriptionRequestTypeEnumSecDef.decode_encode, some_bind]
  dsimp only
  rw [SecurityRequestType.decode_encode, some_bind]
  rfl

end SecurityDefinitionRequestMessage

/-- Market Data Request Message M D Entry Type Grp Group: 1 bytes -/
structure MarketDataRequestMessageMDEntryTypeGrpGroup where
  mdEntryTypeOptional : MdEntryTypeOptional
  deriving DecidableEq, Repr

namespace MarketDataRequestMessageMDEntryTypeGrpGroup

def encode (message : MarketDataRequestMessageMDEntryTypeGrpGroup) : List UInt8 :=
  MdEntryTypeOptional.encode message.mdEntryTypeOptional

def decode (bytes : List UInt8) : Option (MarketDataRequestMessageMDEntryTypeGrpGroup × List UInt8) := do
  let (mdEntryTypeOptional, bytes) ← MdEntryTypeOptional.decode bytes
  pure ({ mdEntryTypeOptional }, bytes)

@[simp] theorem encode_length (message : MarketDataRequestMessageMDEntryTypeGrpGroup) : (encode message).length = 1 := by
  unfold encode
  simp only [MdEntryTypeOptional.encode_length]

theorem encode_length_pos (message : MarketDataRequestMessageMDEntryTypeGrpGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataRequestMessageMDEntryTypeGrpGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [MdEntryTypeOptional.decode_encode, some_bind]
  rfl

end MarketDataRequestMessageMDEntryTypeGrpGroup

/-- Market Data Request Message M D Entry Type Grp Groups -/
structure MarketDataRequestMessageMDEntryTypeGrpGroups where
  blockLength : BitVec 16
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  marketDataRequestMessageMDEntryTypeGrpGroup : Bounded 2 MarketDataRequestMessageMDEntryTypeGrpGroup
  deriving DecidableEq, Repr

namespace MarketDataRequestMessageMDEntryTypeGrpGroups

def encode (message : MarketDataRequestMessageMDEntryTypeGrpGroups) : List UInt8 :=
  encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (BitVec.ofNat (8 * 2) message.marketDataRequestMessageMDEntryTypeGrpGroup.val.length)
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (encodeMany MarketDataRequestMessageMDEntryTypeGrpGroup.encode message.marketDataRequestMessageMDEntryTypeGrpGroup.val))))

def decode (bytes : List UInt8) : Option (MarketDataRequestMessageMDEntryTypeGrpGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (numInGroup, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (marketDataRequestMessageMDEntryTypeGrpGroup_, bytes) ← decodeMany MarketDataRequestMessageMDEntryTypeGrpGroup.decode numInGroup.toNat bytes
  if fits_marketDataRequestMessageMDEntryTypeGrpGroup : marketDataRequestMessageMDEntryTypeGrpGroup_.length < 256 ^ 2 then
    pure ({ blockLength, numGroups, numVarDataFields, marketDataRequestMessageMDEntryTypeGrpGroup := ⟨marketDataRequestMessageMDEntryTypeGrpGroup_, fits_marketDataRequestMessageMDEntryTypeGrpGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataRequestMessageMDEntryTypeGrpGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataRequestMessageMDEntryTypeGrpGroups) : (encode message).length ≤ 65543 := by
  have bound_marketDataRequestMessageMDEntryTypeGrpGroup := message.marketDataRequestMessageMDEntryTypeGrpGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const MarketDataRequestMessageMDEntryTypeGrpGroup.encode 1 MarketDataRequestMessageMDEntryTypeGrpGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataRequestMessageMDEntryTypeGrpGroups) (rest : List UInt8) :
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
  rw [decodeMany_bounded 2 MarketDataRequestMessageMDEntryTypeGrpGroup.encode MarketDataRequestMessageMDEntryTypeGrpGroup.decode MarketDataRequestMessageMDEntryTypeGrpGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataRequestMessageMDEntryTypeGrpGroup.length_lt]
  rfl

end MarketDataRequestMessageMDEntryTypeGrpGroups

/-- Market Data Request Message Related Sym Grp Group: 11 bytes -/
structure MarketDataRequestMessageRelatedSymGrpGroup where
  securityIdOptional : Alpha 10
  screenedMdRequestType : BitVec 8
  deriving DecidableEq, Repr

namespace MarketDataRequestMessageRelatedSymGrpGroup

def encode (message : MarketDataRequestMessageRelatedSymGrpGroup) : List UInt8 :=
  Alpha.encode message.securityIdOptional
    ++ (encodeUInt 1 message.screenedMdRequestType)

def decode (bytes : List UInt8) : Option (MarketDataRequestMessageRelatedSymGrpGroup × List UInt8) := do
  let (securityIdOptional, bytes) ← Alpha.decode 10 bytes
  let (screenedMdRequestType, bytes) ← decodeUInt 1 bytes
  pure ({ securityIdOptional, screenedMdRequestType }, bytes)

@[simp] theorem encode_length (message : MarketDataRequestMessageRelatedSymGrpGroup) : (encode message).length = 11 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : MarketDataRequestMessageRelatedSymGrpGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataRequestMessageRelatedSymGrpGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end MarketDataRequestMessageRelatedSymGrpGroup

/-- Market Data Request Message Related Sym Grp Groups -/
structure MarketDataRequestMessageRelatedSymGrpGroups where
  blockLength : BitVec 16
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  marketDataRequestMessageRelatedSymGrpGroup : Bounded 2 MarketDataRequestMessageRelatedSymGrpGroup
  deriving DecidableEq, Repr

namespace MarketDataRequestMessageRelatedSymGrpGroups

def encode (message : MarketDataRequestMessageRelatedSymGrpGroups) : List UInt8 :=
  encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (BitVec.ofNat (8 * 2) message.marketDataRequestMessageRelatedSymGrpGroup.val.length)
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (encodeMany MarketDataRequestMessageRelatedSymGrpGroup.encode message.marketDataRequestMessageRelatedSymGrpGroup.val))))

def decode (bytes : List UInt8) : Option (MarketDataRequestMessageRelatedSymGrpGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (numInGroup, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (marketDataRequestMessageRelatedSymGrpGroup_, bytes) ← decodeMany MarketDataRequestMessageRelatedSymGrpGroup.decode numInGroup.toNat bytes
  if fits_marketDataRequestMessageRelatedSymGrpGroup : marketDataRequestMessageRelatedSymGrpGroup_.length < 256 ^ 2 then
    pure ({ blockLength, numGroups, numVarDataFields, marketDataRequestMessageRelatedSymGrpGroup := ⟨marketDataRequestMessageRelatedSymGrpGroup_, fits_marketDataRequestMessageRelatedSymGrpGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataRequestMessageRelatedSymGrpGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataRequestMessageRelatedSymGrpGroups) : (encode message).length ≤ 720893 := by
  have bound_marketDataRequestMessageRelatedSymGrpGroup := message.marketDataRequestMessageRelatedSymGrpGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const MarketDataRequestMessageRelatedSymGrpGroup.encode 11 MarketDataRequestMessageRelatedSymGrpGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataRequestMessageRelatedSymGrpGroups) (rest : List UInt8) :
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
  rw [decodeMany_bounded 2 MarketDataRequestMessageRelatedSymGrpGroup.encode MarketDataRequestMessageRelatedSymGrpGroup.decode MarketDataRequestMessageRelatedSymGrpGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataRequestMessageRelatedSymGrpGroup.length_lt]
  rfl

end MarketDataRequestMessageRelatedSymGrpGroups

/-- Market Data Request Message -/
structure MarketDataRequestMessage where
  mdReqId : Alpha 8
  subscriptionRequestTypeSubscriptionRequestTypeEnum : SubscriptionRequestTypeSubscriptionRequestTypeEnum
  marketDataRequestMessageMDEntryTypeGrpGroups : MarketDataRequestMessageMDEntryTypeGrpGroups
  marketDataRequestMessageRelatedSymGrpGroups : MarketDataRequestMessageRelatedSymGrpGroups
  deriving DecidableEq, Repr

namespace MarketDataRequestMessage

def encode (message : MarketDataRequestMessage) : List UInt8 :=
  Alpha.encode message.mdReqId
    ++ (SubscriptionRequestTypeSubscriptionRequestTypeEnum.encode message.subscriptionRequestTypeSubscriptionRequestTypeEnum
    ++ (MarketDataRequestMessageMDEntryTypeGrpGroups.encode message.marketDataRequestMessageMDEntryTypeGrpGroups
    ++ (MarketDataRequestMessageRelatedSymGrpGroups.encode message.marketDataRequestMessageRelatedSymGrpGroups)))

def decode (bytes : List UInt8) : Option (MarketDataRequestMessage × List UInt8) := do
  let (mdReqId, bytes) ← Alpha.decode 8 bytes
  let (subscriptionRequestTypeSubscriptionRequestTypeEnum, bytes) ← SubscriptionRequestTypeSubscriptionRequestTypeEnum.decode bytes
  let (marketDataRequestMessageMDEntryTypeGrpGroups, bytes) ← MarketDataRequestMessageMDEntryTypeGrpGroups.decode bytes
  let (marketDataRequestMessageRelatedSymGrpGroups, bytes) ← MarketDataRequestMessageRelatedSymGrpGroups.decode bytes
  pure ({ mdReqId, subscriptionRequestTypeSubscriptionRequestTypeEnum, marketDataRequestMessageMDEntryTypeGrpGroups, marketDataRequestMessageRelatedSymGrpGroups }, bytes)

theorem encode_length_pos (message : MarketDataRequestMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [Alpha.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataRequestMessage) : (encode message).length ≤ 786445 := by
  have bound_marketDataRequestMessageMDEntryTypeGrpGroups := MarketDataRequestMessageMDEntryTypeGrpGroups.encode_length_le message.marketDataRequestMessageMDEntryTypeGrpGroups
  have bound_marketDataRequestMessageRelatedSymGrpGroups := MarketDataRequestMessageRelatedSymGrpGroups.encode_length_le message.marketDataRequestMessageRelatedSymGrpGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, Alpha.encode_length, SubscriptionRequestTypeSubscriptionRequestTypeEnum.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SubscriptionRequestTypeSubscriptionRequestTypeEnum.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, MarketDataRequestMessageMDEntryTypeGrpGroups.decode_encode, some_bind]
  dsimp only
  rw [MarketDataRequestMessageRelatedSymGrpGroups.decode_encode, some_bind]
  rfl

end MarketDataRequestMessage

/-- Md Req Rej Reason -/
structure MdReqRejReason where
  mdReqRejReasonData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace MdReqRejReason

def encode (message : MdReqRejReason) : List UInt8 :=
  encodeUInt 2 (BitVec.ofNat (8 * 2) message.mdReqRejReasonData.val.length)
    ++ (encodeMany Byte.encode message.mdReqRejReasonData.val)

def decode (bytes : List UInt8) : Option (MdReqRejReason × List UInt8) := do
  let (mdReqRejReasonLength, bytes) ← decodeUInt 2 bytes
  let (mdReqRejReasonData_, bytes) ← decodeMany Byte.decode mdReqRejReasonLength.toNat bytes
  if fits_mdReqRejReasonData : mdReqRejReasonData_.length < 256 ^ 2 then
    pure ({ mdReqRejReasonData := ⟨mdReqRejReasonData_, fits_mdReqRejReasonData⟩ }, bytes)
  else none

theorem encode_length_pos (message : MdReqRejReason) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MdReqRejReason) : (encode message).length ≤ 65537 := by
  have bound_mdReqRejReasonData := message.mdReqRejReasonData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : MdReqRejReason) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.mdReqRejReasonData.length_lt]
  rfl

end MdReqRejReason

/-- Market Data Request Rejection Message -/
structure MarketDataRequestRejectionMessage where
  mdReqId : Alpha 8
  mdReqRejReason : MdReqRejReason
  deriving DecidableEq, Repr

namespace MarketDataRequestRejectionMessage

def encode (message : MarketDataRequestRejectionMessage) : List UInt8 :=
  Alpha.encode message.mdReqId
    ++ (MdReqRejReason.encode message.mdReqRejReason)

def decode (bytes : List UInt8) : Option (MarketDataRequestRejectionMessage × List UInt8) := do
  let (mdReqId, bytes) ← Alpha.decode 8 bytes
  let (mdReqRejReason, bytes) ← MdReqRejReason.decode bytes
  pure ({ mdReqId, mdReqRejReason }, bytes)

theorem encode_length_pos (message : MarketDataRequestRejectionMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [Alpha.encode_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataRequestRejectionMessage) : (encode message).length ≤ 65545 := by
  have bound_mdReqRejReason := MdReqRejReason.encode_length_le message.mdReqRejReason
  unfold encode
  simp only [List.length_append, Alpha.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataRequestRejectionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [MdReqRejReason.decode_encode, some_bind]
  rfl

end MarketDataRequestRejectionMessage

/-- Security Definition Message Rate Precision Grp Group: 25 bytes -/
structure SecurityDefinitionMessageRatePrecisionGrpGroup where
  minimumValue : BitVec 64
  maximumValue : BitVec 64
  ratePrecision : BitVec 64
  rightDps : BitVec 8
  deriving DecidableEq, Repr

namespace SecurityDefinitionMessageRatePrecisionGrpGroup

def encode (message : SecurityDefinitionMessageRatePrecisionGrpGroup) : List UInt8 :=
  encodeUInt 8 message.minimumValue
    ++ (encodeUInt 8 message.maximumValue
    ++ (encodeUInt 8 message.ratePrecision
    ++ (encodeUInt 1 message.rightDps)))

def decode (bytes : List UInt8) : Option (SecurityDefinitionMessageRatePrecisionGrpGroup × List UInt8) := do
  let (minimumValue, bytes) ← decodeUInt 8 bytes
  let (maximumValue, bytes) ← decodeUInt 8 bytes
  let (ratePrecision, bytes) ← decodeUInt 8 bytes
  let (rightDps, bytes) ← decodeUInt 1 bytes
  pure ({ minimumValue, maximumValue, ratePrecision, rightDps }, bytes)

@[simp] theorem encode_length (message : SecurityDefinitionMessageRatePrecisionGrpGroup) : (encode message).length = 25 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]

theorem encode_length_pos (message : SecurityDefinitionMessageRatePrecisionGrpGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityDefinitionMessageRatePrecisionGrpGroup) (rest : List UInt8) :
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

end SecurityDefinitionMessageRatePrecisionGrpGroup

/-- Security Definition Message Rate Precision Grp Groups -/
structure SecurityDefinitionMessageRatePrecisionGrpGroups where
  blockLength : BitVec 16
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  securityDefinitionMessageRatePrecisionGrpGroup : Bounded 2 SecurityDefinitionMessageRatePrecisionGrpGroup
  deriving DecidableEq, Repr

namespace SecurityDefinitionMessageRatePrecisionGrpGroups

def encode (message : SecurityDefinitionMessageRatePrecisionGrpGroups) : List UInt8 :=
  encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (BitVec.ofNat (8 * 2) message.securityDefinitionMessageRatePrecisionGrpGroup.val.length)
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (encodeMany SecurityDefinitionMessageRatePrecisionGrpGroup.encode message.securityDefinitionMessageRatePrecisionGrpGroup.val))))

def decode (bytes : List UInt8) : Option (SecurityDefinitionMessageRatePrecisionGrpGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (numInGroup, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (securityDefinitionMessageRatePrecisionGrpGroup_, bytes) ← decodeMany SecurityDefinitionMessageRatePrecisionGrpGroup.decode numInGroup.toNat bytes
  if fits_securityDefinitionMessageRatePrecisionGrpGroup : securityDefinitionMessageRatePrecisionGrpGroup_.length < 256 ^ 2 then
    pure ({ blockLength, numGroups, numVarDataFields, securityDefinitionMessageRatePrecisionGrpGroup := ⟨securityDefinitionMessageRatePrecisionGrpGroup_, fits_securityDefinitionMessageRatePrecisionGrpGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : SecurityDefinitionMessageRatePrecisionGrpGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SecurityDefinitionMessageRatePrecisionGrpGroups) : (encode message).length ≤ 1638383 := by
  have bound_securityDefinitionMessageRatePrecisionGrpGroup := message.securityDefinitionMessageRatePrecisionGrpGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const SecurityDefinitionMessageRatePrecisionGrpGroup.encode 25 SecurityDefinitionMessageRatePrecisionGrpGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : SecurityDefinitionMessageRatePrecisionGrpGroups) (rest : List UInt8) :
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
  rw [decodeMany_bounded 2 SecurityDefinitionMessageRatePrecisionGrpGroup.encode SecurityDefinitionMessageRatePrecisionGrpGroup.decode SecurityDefinitionMessageRatePrecisionGrpGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.securityDefinitionMessageRatePrecisionGrpGroup.length_lt]
  rfl

end SecurityDefinitionMessageRatePrecisionGrpGroups

/-- Security Definition Message Sec Alt I D Grp Group: 13 bytes -/
structure SecurityDefinitionMessageSecAltIDGrpGroup where
  securityAltId : Alpha 12
  securityAltIdSource : SecurityAltIdSource
  deriving DecidableEq, Repr

namespace SecurityDefinitionMessageSecAltIDGrpGroup

def encode (message : SecurityDefinitionMessageSecAltIDGrpGroup) : List UInt8 :=
  Alpha.encode message.securityAltId
    ++ (SecurityAltIdSource.encode message.securityAltIdSource)

def decode (bytes : List UInt8) : Option (SecurityDefinitionMessageSecAltIDGrpGroup × List UInt8) := do
  let (securityAltId, bytes) ← Alpha.decode 12 bytes
  let (securityAltIdSource, bytes) ← SecurityAltIdSource.decode bytes
  pure ({ securityAltId, securityAltIdSource }, bytes)

@[simp] theorem encode_length (message : SecurityDefinitionMessageSecAltIDGrpGroup) : (encode message).length = 13 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, SecurityAltIdSource.encode_length]

theorem encode_length_pos (message : SecurityDefinitionMessageSecAltIDGrpGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityDefinitionMessageSecAltIDGrpGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [SecurityAltIdSource.decode_encode, some_bind]
  rfl

end SecurityDefinitionMessageSecAltIDGrpGroup

/-- Security Definition Message Sec Alt I D Grp Groups -/
structure SecurityDefinitionMessageSecAltIDGrpGroups where
  blockLength : BitVec 16
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  securityDefinitionMessageSecAltIDGrpGroup : Bounded 2 SecurityDefinitionMessageSecAltIDGrpGroup
  deriving DecidableEq, Repr

namespace SecurityDefinitionMessageSecAltIDGrpGroups

def encode (message : SecurityDefinitionMessageSecAltIDGrpGroups) : List UInt8 :=
  encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (BitVec.ofNat (8 * 2) message.securityDefinitionMessageSecAltIDGrpGroup.val.length)
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (encodeMany SecurityDefinitionMessageSecAltIDGrpGroup.encode message.securityDefinitionMessageSecAltIDGrpGroup.val))))

def decode (bytes : List UInt8) : Option (SecurityDefinitionMessageSecAltIDGrpGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (numInGroup, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (securityDefinitionMessageSecAltIDGrpGroup_, bytes) ← decodeMany SecurityDefinitionMessageSecAltIDGrpGroup.decode numInGroup.toNat bytes
  if fits_securityDefinitionMessageSecAltIDGrpGroup : securityDefinitionMessageSecAltIDGrpGroup_.length < 256 ^ 2 then
    pure ({ blockLength, numGroups, numVarDataFields, securityDefinitionMessageSecAltIDGrpGroup := ⟨securityDefinitionMessageSecAltIDGrpGroup_, fits_securityDefinitionMessageSecAltIDGrpGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : SecurityDefinitionMessageSecAltIDGrpGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SecurityDefinitionMessageSecAltIDGrpGroups) : (encode message).length ≤ 851963 := by
  have bound_securityDefinitionMessageSecAltIDGrpGroup := message.securityDefinitionMessageSecAltIDGrpGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const SecurityDefinitionMessageSecAltIDGrpGroup.encode 13 SecurityDefinitionMessageSecAltIDGrpGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : SecurityDefinitionMessageSecAltIDGrpGroups) (rest : List UInt8) :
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
  rw [decodeMany_bounded 2 SecurityDefinitionMessageSecAltIDGrpGroup.encode SecurityDefinitionMessageSecAltIDGrpGroup.decode SecurityDefinitionMessageSecAltIDGrpGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.securityDefinitionMessageSecAltIDGrpGroup.length_lt]
  rfl

end SecurityDefinitionMessageSecAltIDGrpGroups

/-- Security Definition Message Legs Grp Group: 20 bytes -/
structure SecurityDefinitionMessageLegsGrpGroup where
  legId : BitVec 8
  legSettlType : Alpha 4
  legSettlDate : BitVec 16
  legSecurityId : Alpha 12
  legSecurityIdSource : LegSecurityIdSource
  deriving DecidableEq, Repr

namespace SecurityDefinitionMessageLegsGrpGroup

def encode (message : SecurityDefinitionMessageLegsGrpGroup) : List UInt8 :=
  encodeUInt 1 message.legId
    ++ (Alpha.encode message.legSettlType
    ++ (encodeUInt 2 message.legSettlDate
    ++ (Alpha.encode message.legSecurityId
    ++ (LegSecurityIdSource.encode message.legSecurityIdSource))))

def decode (bytes : List UInt8) : Option (SecurityDefinitionMessageLegsGrpGroup × List UInt8) := do
  let (legId, bytes) ← decodeUInt 1 bytes
  let (legSettlType, bytes) ← Alpha.decode 4 bytes
  let (legSettlDate, bytes) ← decodeUInt 2 bytes
  let (legSecurityId, bytes) ← Alpha.decode 12 bytes
  let (legSecurityIdSource, bytes) ← LegSecurityIdSource.decode bytes
  pure ({ legId, legSettlType, legSettlDate, legSecurityId, legSecurityIdSource }, bytes)

@[simp] theorem encode_length (message : SecurityDefinitionMessageLegsGrpGroup) : (encode message).length = 20 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length, LegSecurityIdSource.encode_length]

theorem encode_length_pos (message : SecurityDefinitionMessageLegsGrpGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityDefinitionMessageLegsGrpGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [LegSecurityIdSource.decode_encode, some_bind]
  rfl

end SecurityDefinitionMessageLegsGrpGroup

/-- Security Definition Message Legs Grp Groups -/
structure SecurityDefinitionMessageLegsGrpGroups where
  blockLength : BitVec 16
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  securityDefinitionMessageLegsGrpGroup : Bounded 2 SecurityDefinitionMessageLegsGrpGroup
  deriving DecidableEq, Repr

namespace SecurityDefinitionMessageLegsGrpGroups

def encode (message : SecurityDefinitionMessageLegsGrpGroups) : List UInt8 :=
  encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (BitVec.ofNat (8 * 2) message.securityDefinitionMessageLegsGrpGroup.val.length)
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (encodeMany SecurityDefinitionMessageLegsGrpGroup.encode message.securityDefinitionMessageLegsGrpGroup.val))))

def decode (bytes : List UInt8) : Option (SecurityDefinitionMessageLegsGrpGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (numInGroup, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (securityDefinitionMessageLegsGrpGroup_, bytes) ← decodeMany SecurityDefinitionMessageLegsGrpGroup.decode numInGroup.toNat bytes
  if fits_securityDefinitionMessageLegsGrpGroup : securityDefinitionMessageLegsGrpGroup_.length < 256 ^ 2 then
    pure ({ blockLength, numGroups, numVarDataFields, securityDefinitionMessageLegsGrpGroup := ⟨securityDefinitionMessageLegsGrpGroup_, fits_securityDefinitionMessageLegsGrpGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : SecurityDefinitionMessageLegsGrpGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SecurityDefinitionMessageLegsGrpGroups) : (encode message).length ≤ 1310708 := by
  have bound_securityDefinitionMessageLegsGrpGroup := message.securityDefinitionMessageLegsGrpGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const SecurityDefinitionMessageLegsGrpGroup.encode 20 SecurityDefinitionMessageLegsGrpGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : SecurityDefinitionMessageLegsGrpGroups) (rest : List UInt8) :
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
  rw [decodeMany_bounded 2 SecurityDefinitionMessageLegsGrpGroup.encode SecurityDefinitionMessageLegsGrpGroup.decode SecurityDefinitionMessageLegsGrpGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.securityDefinitionMessageLegsGrpGroup.length_lt]
  rfl

end SecurityDefinitionMessageLegsGrpGroups

/-- Security Definition Message Iceberg Tip Delay Grp Group: 18 bytes -/
structure SecurityDefinitionMessageIcebergTipDelayGrpGroup where
  icebergTipDelayId : Alpha 10
  minReplenishDelay : BitVec 32
  maxReplenishDelay : BitVec 32
  deriving DecidableEq, Repr

namespace SecurityDefinitionMessageIcebergTipDelayGrpGroup

def encode (message : SecurityDefinitionMessageIcebergTipDelayGrpGroup) : List UInt8 :=
  Alpha.encode message.icebergTipDelayId
    ++ (encodeUInt 4 message.minReplenishDelay
    ++ (encodeUInt 4 message.maxReplenishDelay))

def decode (bytes : List UInt8) : Option (SecurityDefinitionMessageIcebergTipDelayGrpGroup × List UInt8) := do
  let (icebergTipDelayId, bytes) ← Alpha.decode 10 bytes
  let (minReplenishDelay, bytes) ← decodeUInt 4 bytes
  let (maxReplenishDelay, bytes) ← decodeUInt 4 bytes
  pure ({ icebergTipDelayId, minReplenishDelay, maxReplenishDelay }, bytes)

@[simp] theorem encode_length (message : SecurityDefinitionMessageIcebergTipDelayGrpGroup) : (encode message).length = 18 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : SecurityDefinitionMessageIcebergTipDelayGrpGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityDefinitionMessageIcebergTipDelayGrpGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end SecurityDefinitionMessageIcebergTipDelayGrpGroup

/-- Security Definition Message Iceberg Tip Delay Grp Groups -/
structure SecurityDefinitionMessageIcebergTipDelayGrpGroups where
  blockLength : BitVec 16
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  securityDefinitionMessageIcebergTipDelayGrpGroup : Bounded 2 SecurityDefinitionMessageIcebergTipDelayGrpGroup
  deriving DecidableEq, Repr

namespace SecurityDefinitionMessageIcebergTipDelayGrpGroups

def encode (message : SecurityDefinitionMessageIcebergTipDelayGrpGroups) : List UInt8 :=
  encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (BitVec.ofNat (8 * 2) message.securityDefinitionMessageIcebergTipDelayGrpGroup.val.length)
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (encodeMany SecurityDefinitionMessageIcebergTipDelayGrpGroup.encode message.securityDefinitionMessageIcebergTipDelayGrpGroup.val))))

def decode (bytes : List UInt8) : Option (SecurityDefinitionMessageIcebergTipDelayGrpGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (numInGroup, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (securityDefinitionMessageIcebergTipDelayGrpGroup_, bytes) ← decodeMany SecurityDefinitionMessageIcebergTipDelayGrpGroup.decode numInGroup.toNat bytes
  if fits_securityDefinitionMessageIcebergTipDelayGrpGroup : securityDefinitionMessageIcebergTipDelayGrpGroup_.length < 256 ^ 2 then
    pure ({ blockLength, numGroups, numVarDataFields, securityDefinitionMessageIcebergTipDelayGrpGroup := ⟨securityDefinitionMessageIcebergTipDelayGrpGroup_, fits_securityDefinitionMessageIcebergTipDelayGrpGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : SecurityDefinitionMessageIcebergTipDelayGrpGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SecurityDefinitionMessageIcebergTipDelayGrpGroups) : (encode message).length ≤ 1179638 := by
  have bound_securityDefinitionMessageIcebergTipDelayGrpGroup := message.securityDefinitionMessageIcebergTipDelayGrpGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const SecurityDefinitionMessageIcebergTipDelayGrpGroup.encode 18 SecurityDefinitionMessageIcebergTipDelayGrpGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : SecurityDefinitionMessageIcebergTipDelayGrpGroups) (rest : List UInt8) :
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
  rw [decodeMany_bounded 2 SecurityDefinitionMessageIcebergTipDelayGrpGroup.encode SecurityDefinitionMessageIcebergTipDelayGrpGroup.decode SecurityDefinitionMessageIcebergTipDelayGrpGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.securityDefinitionMessageIcebergTipDelayGrpGroup.length_lt]
  rfl

end SecurityDefinitionMessageIcebergTipDelayGrpGroups

/-- Security Definition Message -/
structure SecurityDefinitionMessage where
  applId : Alpha 8
  applSeqNo : BitVec 64
  lastRptRequested : BitVec 8
  securityStatus : SecurityStatus
  securityType : Alpha 8
  settlType : Alpha 4
  settlDate : BitVec 16
  fixingDate : BitVec 16
  currency1 : Alpha 3
  currency2 : Alpha 3
  symbol : Alpha 7
  bookDepthPriceThreshold : BitVec 64
  depthOfBook : BitVec 32
  mdPrimaryPort : BitVec 16
  mdSecondaryPort : BitVec 16
  minQty : BitVec 64
  lotSize : BitVec 64
  exDestination : BitVec 8
  marketSegmentId : BitVec 8
  mdSubBookTypeOptional : BitVec 8
  securityResponseType : SecurityResponseType
  securityRejectReason : SecurityRejectReason
  timedOrderMinDuration : BitVec 32
  timedOrderMaxDuration : BitVec 32
  minimumQuoteLife : BitVec 32
  minIcebergOrderTipSize : BitVec 64
  maxIcebergOrderTipSize : BitVec 64
  securityDefinitionMessageRatePrecisionGrpGroups : SecurityDefinitionMessageRatePrecisionGrpGroups
  securityDefinitionMessageSecAltIDGrpGroups : SecurityDefinitionMessageSecAltIDGrpGroups
  securityDefinitionMessageLegsGrpGroups : SecurityDefinitionMessageLegsGrpGroups
  securityDefinitionMessageIcebergTipDelayGrpGroups : SecurityDefinitionMessageIcebergTipDelayGrpGroups
  deriving DecidableEq, Repr

namespace SecurityDefinitionMessage

def encode (message : SecurityDefinitionMessage) : List UInt8 :=
  Alpha.encode message.applId
    ++ (encodeUInt 8 message.applSeqNo
    ++ (encodeUInt 1 message.lastRptRequested
    ++ (SecurityStatus.encode message.securityStatus
    ++ (Alpha.encode message.securityType
    ++ (Alpha.encode message.settlType
    ++ (encodeUInt 2 message.settlDate
    ++ (encodeUInt 2 message.fixingDate
    ++ (Alpha.encode message.currency1
    ++ (Alpha.encode message.currency2
    ++ (Alpha.encode message.symbol
    ++ (encodeUInt 8 message.bookDepthPriceThreshold
    ++ (encodeUInt 4 message.depthOfBook
    ++ (encodeUInt 2 message.mdPrimaryPort
    ++ (encodeUInt 2 message.mdSecondaryPort
    ++ (encodeUInt 8 message.minQty
    ++ (encodeUInt 8 message.lotSize
    ++ (encodeUInt 1 message.exDestination
    ++ (encodeUInt 1 message.marketSegmentId
    ++ (encodeUInt 1 message.mdSubBookTypeOptional
    ++ (SecurityResponseType.encode message.securityResponseType
    ++ (SecurityRejectReason.encode message.securityRejectReason
    ++ (encodeUInt 4 message.timedOrderMinDuration
    ++ (encodeUInt 4 message.timedOrderMaxDuration
    ++ (encodeUInt 4 message.minimumQuoteLife
    ++ (encodeUInt 8 message.minIcebergOrderTipSize
    ++ (encodeUInt 8 message.maxIcebergOrderTipSize
    ++ (SecurityDefinitionMessageRatePrecisionGrpGroups.encode message.securityDefinitionMessageRatePrecisionGrpGroups
    ++ (SecurityDefinitionMessageSecAltIDGrpGroups.encode message.securityDefinitionMessageSecAltIDGrpGroups
    ++ (SecurityDefinitionMessageLegsGrpGroups.encode message.securityDefinitionMessageLegsGrpGroups
    ++ (SecurityDefinitionMessageIcebergTipDelayGrpGroups.encode message.securityDefinitionMessageIcebergTipDelayGrpGroups))))))))))))))))))))))))))))))

-- a long run of fields nests deeper than the elaborator's default limit
set_option maxRecDepth 4096 in
def decode (bytes : List UInt8) : Option (SecurityDefinitionMessage × List UInt8) := do
  let (applId, bytes) ← Alpha.decode 8 bytes
  let (applSeqNo, bytes) ← decodeUInt 8 bytes
  let (lastRptRequested, bytes) ← decodeUInt 1 bytes
  let (securityStatus, bytes) ← SecurityStatus.decode bytes
  let (securityType, bytes) ← Alpha.decode 8 bytes
  let (settlType, bytes) ← Alpha.decode 4 bytes
  let (settlDate, bytes) ← decodeUInt 2 bytes
  let (fixingDate, bytes) ← decodeUInt 2 bytes
  let (currency1, bytes) ← Alpha.decode 3 bytes
  let (currency2, bytes) ← Alpha.decode 3 bytes
  let (symbol, bytes) ← Alpha.decode 7 bytes
  let (bookDepthPriceThreshold, bytes) ← decodeUInt 8 bytes
  let (depthOfBook, bytes) ← decodeUInt 4 bytes
  let (mdPrimaryPort, bytes) ← decodeUInt 2 bytes
  let (mdSecondaryPort, bytes) ← decodeUInt 2 bytes
  let (minQty, bytes) ← decodeUInt 8 bytes
  let (lotSize, bytes) ← decodeUInt 8 bytes
  let (exDestination, bytes) ← decodeUInt 1 bytes
  let (marketSegmentId, bytes) ← decodeUInt 1 bytes
  let (mdSubBookTypeOptional, bytes) ← decodeUInt 1 bytes
  let (securityResponseType, bytes) ← SecurityResponseType.decode bytes
  let (securityRejectReason, bytes) ← SecurityRejectReason.decode bytes
  let (timedOrderMinDuration, bytes) ← decodeUInt 4 bytes
  let (timedOrderMaxDuration, bytes) ← decodeUInt 4 bytes
  let (minimumQuoteLife, bytes) ← decodeUInt 4 bytes
  let (minIcebergOrderTipSize, bytes) ← decodeUInt 8 bytes
  let (maxIcebergOrderTipSize, bytes) ← decodeUInt 8 bytes
  let (securityDefinitionMessageRatePrecisionGrpGroups, bytes) ← SecurityDefinitionMessageRatePrecisionGrpGroups.decode bytes
  let (securityDefinitionMessageSecAltIDGrpGroups, bytes) ← SecurityDefinitionMessageSecAltIDGrpGroups.decode bytes
  let (securityDefinitionMessageLegsGrpGroups, bytes) ← SecurityDefinitionMessageLegsGrpGroups.decode bytes
  let (securityDefinitionMessageIcebergTipDelayGrpGroups, bytes) ← SecurityDefinitionMessageIcebergTipDelayGrpGroups.decode bytes
  pure ({ applId, applSeqNo, lastRptRequested, securityStatus, securityType, settlType, settlDate, fixingDate, currency1, currency2, symbol, bookDepthPriceThreshold, depthOfBook, mdPrimaryPort, mdSecondaryPort, minQty, lotSize, exDestination, marketSegmentId, mdSubBookTypeOptional, securityResponseType, securityRejectReason, timedOrderMinDuration, timedOrderMaxDuration, minimumQuoteLife, minIcebergOrderTipSize, maxIcebergOrderTipSize, securityDefinitionMessageRatePrecisionGrpGroups, securityDefinitionMessageSecAltIDGrpGroups, securityDefinitionMessageLegsGrpGroups, securityDefinitionMessageIcebergTipDelayGrpGroups }, bytes)

theorem encode_length_pos (message : SecurityDefinitionMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [Alpha.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : SecurityDefinitionMessage) : (encode message).length ≤ 4980804 := by
  have bound_securityDefinitionMessageRatePrecisionGrpGroups := SecurityDefinitionMessageRatePrecisionGrpGroups.encode_length_le message.securityDefinitionMessageRatePrecisionGrpGroups
  have bound_securityDefinitionMessageSecAltIDGrpGroups := SecurityDefinitionMessageSecAltIDGrpGroups.encode_length_le message.securityDefinitionMessageSecAltIDGrpGroups
  have bound_securityDefinitionMessageLegsGrpGroups := SecurityDefinitionMessageLegsGrpGroups.encode_length_le message.securityDefinitionMessageLegsGrpGroups
  have bound_securityDefinitionMessageIcebergTipDelayGrpGroups := SecurityDefinitionMessageIcebergTipDelayGrpGroups.encode_length_le message.securityDefinitionMessageIcebergTipDelayGrpGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, Alpha.encode_length, encodeUInt_length, SecurityStatus.encode_length, SecurityResponseType.encode_length, SecurityRejectReason.encode_length]
  omega

set_option maxRecDepth 4096 in
@[simp] theorem decode_encode (message : SecurityDefinitionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, SecurityStatus.decode_encode, some_bind]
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
  rw [List.append_assoc, SecurityResponseType.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SecurityRejectReason.decode_encode, some_bind]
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
  rw [List.append_assoc, SecurityDefinitionMessageRatePrecisionGrpGroups.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SecurityDefinitionMessageSecAltIDGrpGroups.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, SecurityDefinitionMessageLegsGrpGroups.decode_encode, some_bind]
  dsimp only
  rw [SecurityDefinitionMessageIcebergTipDelayGrpGroups.decode_encode, some_bind]
  rfl

end SecurityDefinitionMessage

/-- Market Data Snapshot Full Refresh Message Parties Group: 10 bytes -/
structure MarketDataSnapshotFullRefreshMessagePartiesGroup where
  partyId : Alpha 8
  partyIdSource : PartyIdSource
  partyRole : BitVec 8
  deriving DecidableEq, Repr

namespace MarketDataSnapshotFullRefreshMessagePartiesGroup

def encode (message : MarketDataSnapshotFullRefreshMessagePartiesGroup) : List UInt8 :=
  Alpha.encode message.partyId
    ++ (PartyIdSource.encode message.partyIdSource
    ++ (encodeUInt 1 message.partyRole))

def decode (bytes : List UInt8) : Option (MarketDataSnapshotFullRefreshMessagePartiesGroup × List UInt8) := do
  let (partyId, bytes) ← Alpha.decode 8 bytes
  let (partyIdSource, bytes) ← PartyIdSource.decode bytes
  let (partyRole, bytes) ← decodeUInt 1 bytes
  pure ({ partyId, partyIdSource, partyRole }, bytes)

@[simp] theorem encode_length (message : MarketDataSnapshotFullRefreshMessagePartiesGroup) : (encode message).length = 10 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, PartyIdSource.encode_length, encodeUInt_length]

theorem encode_length_pos (message : MarketDataSnapshotFullRefreshMessagePartiesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataSnapshotFullRefreshMessagePartiesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, PartyIdSource.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end MarketDataSnapshotFullRefreshMessagePartiesGroup

/-- Market Data Snapshot Full Refresh Message Parties Groups -/
structure MarketDataSnapshotFullRefreshMessagePartiesGroups where
  blockLength : BitVec 16
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  marketDataSnapshotFullRefreshMessagePartiesGroup : Bounded 2 MarketDataSnapshotFullRefreshMessagePartiesGroup
  deriving DecidableEq, Repr

namespace MarketDataSnapshotFullRefreshMessagePartiesGroups

def encode (message : MarketDataSnapshotFullRefreshMessagePartiesGroups) : List UInt8 :=
  encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (BitVec.ofNat (8 * 2) message.marketDataSnapshotFullRefreshMessagePartiesGroup.val.length)
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (encodeMany MarketDataSnapshotFullRefreshMessagePartiesGroup.encode message.marketDataSnapshotFullRefreshMessagePartiesGroup.val))))

def decode (bytes : List UInt8) : Option (MarketDataSnapshotFullRefreshMessagePartiesGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (numInGroup, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (marketDataSnapshotFullRefreshMessagePartiesGroup_, bytes) ← decodeMany MarketDataSnapshotFullRefreshMessagePartiesGroup.decode numInGroup.toNat bytes
  if fits_marketDataSnapshotFullRefreshMessagePartiesGroup : marketDataSnapshotFullRefreshMessagePartiesGroup_.length < 256 ^ 2 then
    pure ({ blockLength, numGroups, numVarDataFields, marketDataSnapshotFullRefreshMessagePartiesGroup := ⟨marketDataSnapshotFullRefreshMessagePartiesGroup_, fits_marketDataSnapshotFullRefreshMessagePartiesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataSnapshotFullRefreshMessagePartiesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataSnapshotFullRefreshMessagePartiesGroups) : (encode message).length ≤ 655358 := by
  have bound_marketDataSnapshotFullRefreshMessagePartiesGroup := message.marketDataSnapshotFullRefreshMessagePartiesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const MarketDataSnapshotFullRefreshMessagePartiesGroup.encode 10 MarketDataSnapshotFullRefreshMessagePartiesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataSnapshotFullRefreshMessagePartiesGroups) (rest : List UInt8) :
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
  rw [decodeMany_bounded 2 MarketDataSnapshotFullRefreshMessagePartiesGroup.encode MarketDataSnapshotFullRefreshMessagePartiesGroup.decode MarketDataSnapshotFullRefreshMessagePartiesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataSnapshotFullRefreshMessagePartiesGroup.length_lt]
  rfl

end MarketDataSnapshotFullRefreshMessagePartiesGroups

/-- Market Data Snapshot Full Refresh Message M D Entries Group -/
structure MarketDataSnapshotFullRefreshMessageMDEntriesGroup where
  mdEntryType : MdEntryType
  mdEntryId : Alpha 20
  mdEntryPx : BitVec 64
  mdEntrySize : BitVec 64
  mdEntryTime : BitVec 64
  numberOfOrders : BitVec 32
  mdEntryPositionNo : BitVec 32
  mdPriceLevel : BitVec 32
  aggressorSide : AggressorSide
  screenedMdType : BitVec 8
  ordPFill : BitVec 8
  mdEntryCalculationPeriod : BitVec 32
  mdEntryClosingTime : BitVec 64
  creditCode : Alpha 4
  marketDataSnapshotFullRefreshMessagePartiesGroups : MarketDataSnapshotFullRefreshMessagePartiesGroups
  deriving DecidableEq, Repr

namespace MarketDataSnapshotFullRefreshMessageMDEntriesGroup

def encode (message : MarketDataSnapshotFullRefreshMessageMDEntriesGroup) : List UInt8 :=
  MdEntryType.encode message.mdEntryType
    ++ (Alpha.encode message.mdEntryId
    ++ (encodeUInt 8 message.mdEntryPx
    ++ (encodeUInt 8 message.mdEntrySize
    ++ (encodeUInt 8 message.mdEntryTime
    ++ (encodeUInt 4 message.numberOfOrders
    ++ (encodeUInt 4 message.mdEntryPositionNo
    ++ (encodeUInt 4 message.mdPriceLevel
    ++ (AggressorSide.encode message.aggressorSide
    ++ (encodeUInt 1 message.screenedMdType
    ++ (encodeUInt 1 message.ordPFill
    ++ (encodeUInt 4 message.mdEntryCalculationPeriod
    ++ (encodeUInt 8 message.mdEntryClosingTime
    ++ (Alpha.encode message.creditCode
    ++ (MarketDataSnapshotFullRefreshMessagePartiesGroups.encode message.marketDataSnapshotFullRefreshMessagePartiesGroups))))))))))))))

def decode (bytes : List UInt8) : Option (MarketDataSnapshotFullRefreshMessageMDEntriesGroup × List UInt8) := do
  let (mdEntryType, bytes) ← MdEntryType.decode bytes
  let (mdEntryId, bytes) ← Alpha.decode 20 bytes
  let (mdEntryPx, bytes) ← decodeUInt 8 bytes
  let (mdEntrySize, bytes) ← decodeUInt 8 bytes
  let (mdEntryTime, bytes) ← decodeUInt 8 bytes
  let (numberOfOrders, bytes) ← decodeUInt 4 bytes
  let (mdEntryPositionNo, bytes) ← decodeUInt 4 bytes
  let (mdPriceLevel, bytes) ← decodeUInt 4 bytes
  let (aggressorSide, bytes) ← AggressorSide.decode bytes
  let (screenedMdType, bytes) ← decodeUInt 1 bytes
  let (ordPFill, bytes) ← decodeUInt 1 bytes
  let (mdEntryCalculationPeriod, bytes) ← decodeUInt 4 bytes
  let (mdEntryClosingTime, bytes) ← decodeUInt 8 bytes
  let (creditCode, bytes) ← Alpha.decode 4 bytes
  let (marketDataSnapshotFullRefreshMessagePartiesGroups, bytes) ← MarketDataSnapshotFullRefreshMessagePartiesGroups.decode bytes
  pure ({ mdEntryType, mdEntryId, mdEntryPx, mdEntrySize, mdEntryTime, numberOfOrders, mdEntryPositionNo, mdPriceLevel, aggressorSide, screenedMdType, ordPFill, mdEntryCalculationPeriod, mdEntryClosingTime, creditCode, marketDataSnapshotFullRefreshMessagePartiesGroups }, bytes)

theorem encode_length_pos (message : MarketDataSnapshotFullRefreshMessageMDEntriesGroup) : (encode message).length > 0 := by
  unfold encode
  simp only [MdEntryType.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataSnapshotFullRefreshMessageMDEntriesGroup) : (encode message).length ≤ 655434 := by
  have bound_marketDataSnapshotFullRefreshMessagePartiesGroups := MarketDataSnapshotFullRefreshMessagePartiesGroups.encode_length_le message.marketDataSnapshotFullRefreshMessagePartiesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, MdEntryType.encode_length, Alpha.encode_length, encodeUInt_length, AggressorSide.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataSnapshotFullRefreshMessageMDEntriesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MdEntryType.decode_encode, some_bind]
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
  rw [List.append_assoc, AggressorSide.decode_encode, some_bind]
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
  rw [MarketDataSnapshotFullRefreshMessagePartiesGroups.decode_encode, some_bind]
  rfl

end MarketDataSnapshotFullRefreshMessageMDEntriesGroup

/-- Market Data Snapshot Full Refresh Message M D Entries Groups -/
structure MarketDataSnapshotFullRefreshMessageMDEntriesGroups where
  blockLength : BitVec 16
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  marketDataSnapshotFullRefreshMessageMDEntriesGroup : Bounded 2 MarketDataSnapshotFullRefreshMessageMDEntriesGroup
  deriving DecidableEq, Repr

namespace MarketDataSnapshotFullRefreshMessageMDEntriesGroups

def encode (message : MarketDataSnapshotFullRefreshMessageMDEntriesGroups) : List UInt8 :=
  encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (BitVec.ofNat (8 * 2) message.marketDataSnapshotFullRefreshMessageMDEntriesGroup.val.length)
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (encodeMany MarketDataSnapshotFullRefreshMessageMDEntriesGroup.encode message.marketDataSnapshotFullRefreshMessageMDEntriesGroup.val))))

def decode (bytes : List UInt8) : Option (MarketDataSnapshotFullRefreshMessageMDEntriesGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (numInGroup, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (marketDataSnapshotFullRefreshMessageMDEntriesGroup_, bytes) ← decodeMany MarketDataSnapshotFullRefreshMessageMDEntriesGroup.decode numInGroup.toNat bytes
  if fits_marketDataSnapshotFullRefreshMessageMDEntriesGroup : marketDataSnapshotFullRefreshMessageMDEntriesGroup_.length < 256 ^ 2 then
    pure ({ blockLength, numGroups, numVarDataFields, marketDataSnapshotFullRefreshMessageMDEntriesGroup := ⟨marketDataSnapshotFullRefreshMessageMDEntriesGroup_, fits_marketDataSnapshotFullRefreshMessageMDEntriesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataSnapshotFullRefreshMessageMDEntriesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataSnapshotFullRefreshMessageMDEntriesGroups) : (encode message).length ≤ 42953867198 := by
  have bound_marketDataSnapshotFullRefreshMessageMDEntriesGroup := message.marketDataSnapshotFullRefreshMessageMDEntriesGroup.length_lt
  have bound_marketDataSnapshotFullRefreshMessageMDEntriesGroup_items := encodeMany_length_le MarketDataSnapshotFullRefreshMessageMDEntriesGroup.encode 655434 MarketDataSnapshotFullRefreshMessageMDEntriesGroup.encode_length_le message.marketDataSnapshotFullRefreshMessageMDEntriesGroup.val
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketDataSnapshotFullRefreshMessageMDEntriesGroups) (rest : List UInt8) :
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
  rw [decodeMany_bounded 2 MarketDataSnapshotFullRefreshMessageMDEntriesGroup.encode MarketDataSnapshotFullRefreshMessageMDEntriesGroup.decode MarketDataSnapshotFullRefreshMessageMDEntriesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataSnapshotFullRefreshMessageMDEntriesGroup.length_lt]
  rfl

end MarketDataSnapshotFullRefreshMessageMDEntriesGroups

/-- Market Data Snapshot Full Refresh Message -/
structure MarketDataSnapshotFullRefreshMessage where
  applId : Alpha 8
  bookStateId : BitVec 64
  conflationIdOptional : BitVec 64
  lastFragment : BitVec 8
  securityIdOptional : Alpha 10
  mdSubBookTypeOptional : BitVec 8
  securityType : Alpha 8
  mdSecurityTradingStatusOptional : BitVec 8
  mdHaltReason : BitVec 8
  creditStateId : BitVec 64
  messageEventSource : BitVec 8
  marketDataSnapshotFullRefreshMessageMDEntriesGroups : MarketDataSnapshotFullRefreshMessageMDEntriesGroups
  deriving DecidableEq, Repr

namespace MarketDataSnapshotFullRefreshMessage

def encode (message : MarketDataSnapshotFullRefreshMessage) : List UInt8 :=
  Alpha.encode message.applId
    ++ (encodeUInt 8 message.bookStateId
    ++ (encodeUInt 8 message.conflationIdOptional
    ++ (encodeUInt 1 message.lastFragment
    ++ (Alpha.encode message.securityIdOptional
    ++ (encodeUInt 1 message.mdSubBookTypeOptional
    ++ (Alpha.encode message.securityType
    ++ (encodeUInt 1 message.mdSecurityTradingStatusOptional
    ++ (encodeUInt 1 message.mdHaltReason
    ++ (encodeUInt 8 message.creditStateId
    ++ (encodeUInt 1 message.messageEventSource
    ++ (MarketDataSnapshotFullRefreshMessageMDEntriesGroups.encode message.marketDataSnapshotFullRefreshMessageMDEntriesGroups)))))))))))

def decode (bytes : List UInt8) : Option (MarketDataSnapshotFullRefreshMessage × List UInt8) := do
  let (applId, bytes) ← Alpha.decode 8 bytes
  let (bookStateId, bytes) ← decodeUInt 8 bytes
  let (conflationIdOptional, bytes) ← decodeUInt 8 bytes
  let (lastFragment, bytes) ← decodeUInt 1 bytes
  let (securityIdOptional, bytes) ← Alpha.decode 10 bytes
  let (mdSubBookTypeOptional, bytes) ← decodeUInt 1 bytes
  let (securityType, bytes) ← Alpha.decode 8 bytes
  let (mdSecurityTradingStatusOptional, bytes) ← decodeUInt 1 bytes
  let (mdHaltReason, bytes) ← decodeUInt 1 bytes
  let (creditStateId, bytes) ← decodeUInt 8 bytes
  let (messageEventSource, bytes) ← decodeUInt 1 bytes
  let (marketDataSnapshotFullRefreshMessageMDEntriesGroups, bytes) ← MarketDataSnapshotFullRefreshMessageMDEntriesGroups.decode bytes
  pure ({ applId, bookStateId, conflationIdOptional, lastFragment, securityIdOptional, mdSubBookTypeOptional, securityType, mdSecurityTradingStatusOptional, mdHaltReason, creditStateId, messageEventSource, marketDataSnapshotFullRefreshMessageMDEntriesGroups }, bytes)

theorem encode_length_pos (message : MarketDataSnapshotFullRefreshMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [Alpha.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataSnapshotFullRefreshMessage) : (encode message).length ≤ 42953867253 := by
  have bound_marketDataSnapshotFullRefreshMessageMDEntriesGroups := MarketDataSnapshotFullRefreshMessageMDEntriesGroups.encode_length_le message.marketDataSnapshotFullRefreshMessageMDEntriesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, Alpha.encode_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketDataSnapshotFullRefreshMessage) (rest : List UInt8) :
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
  rw [MarketDataSnapshotFullRefreshMessageMDEntriesGroups.decode_encode, some_bind]
  rfl

end MarketDataSnapshotFullRefreshMessage

/-- Market Data Incremental Refresh Message Parties Group: 10 bytes -/
structure MarketDataIncrementalRefreshMessagePartiesGroup where
  partyId : Alpha 8
  partyIdSource : PartyIdSource
  partyRole : BitVec 8
  deriving DecidableEq, Repr

namespace MarketDataIncrementalRefreshMessagePartiesGroup

def encode (message : MarketDataIncrementalRefreshMessagePartiesGroup) : List UInt8 :=
  Alpha.encode message.partyId
    ++ (PartyIdSource.encode message.partyIdSource
    ++ (encodeUInt 1 message.partyRole))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalRefreshMessagePartiesGroup × List UInt8) := do
  let (partyId, bytes) ← Alpha.decode 8 bytes
  let (partyIdSource, bytes) ← PartyIdSource.decode bytes
  let (partyRole, bytes) ← decodeUInt 1 bytes
  pure ({ partyId, partyIdSource, partyRole }, bytes)

@[simp] theorem encode_length (message : MarketDataIncrementalRefreshMessagePartiesGroup) : (encode message).length = 10 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, PartyIdSource.encode_length, encodeUInt_length]

theorem encode_length_pos (message : MarketDataIncrementalRefreshMessagePartiesGroup) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataIncrementalRefreshMessagePartiesGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, PartyIdSource.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end MarketDataIncrementalRefreshMessagePartiesGroup

/-- Market Data Incremental Refresh Message Parties Groups -/
structure MarketDataIncrementalRefreshMessagePartiesGroups where
  blockLength : BitVec 16
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  marketDataIncrementalRefreshMessagePartiesGroup : Bounded 2 MarketDataIncrementalRefreshMessagePartiesGroup
  deriving DecidableEq, Repr

namespace MarketDataIncrementalRefreshMessagePartiesGroups

def encode (message : MarketDataIncrementalRefreshMessagePartiesGroups) : List UInt8 :=
  encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (BitVec.ofNat (8 * 2) message.marketDataIncrementalRefreshMessagePartiesGroup.val.length)
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (encodeMany MarketDataIncrementalRefreshMessagePartiesGroup.encode message.marketDataIncrementalRefreshMessagePartiesGroup.val))))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalRefreshMessagePartiesGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (numInGroup, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (marketDataIncrementalRefreshMessagePartiesGroup_, bytes) ← decodeMany MarketDataIncrementalRefreshMessagePartiesGroup.decode numInGroup.toNat bytes
  if fits_marketDataIncrementalRefreshMessagePartiesGroup : marketDataIncrementalRefreshMessagePartiesGroup_.length < 256 ^ 2 then
    pure ({ blockLength, numGroups, numVarDataFields, marketDataIncrementalRefreshMessagePartiesGroup := ⟨marketDataIncrementalRefreshMessagePartiesGroup_, fits_marketDataIncrementalRefreshMessagePartiesGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataIncrementalRefreshMessagePartiesGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalRefreshMessagePartiesGroups) : (encode message).length ≤ 655358 := by
  have bound_marketDataIncrementalRefreshMessagePartiesGroup := message.marketDataIncrementalRefreshMessagePartiesGroup.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length, encodeMany_length_const MarketDataIncrementalRefreshMessagePartiesGroup.encode 10 MarketDataIncrementalRefreshMessagePartiesGroup.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalRefreshMessagePartiesGroups) (rest : List UInt8) :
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
  rw [decodeMany_bounded 2 MarketDataIncrementalRefreshMessagePartiesGroup.encode MarketDataIncrementalRefreshMessagePartiesGroup.decode MarketDataIncrementalRefreshMessagePartiesGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataIncrementalRefreshMessagePartiesGroup.length_lt]
  rfl

end MarketDataIncrementalRefreshMessagePartiesGroups

/-- Market Data Incremental Refresh Message M D Inc Grp Group -/
structure MarketDataIncrementalRefreshMessageMDIncGrpGroup where
  mdUpdateAction : MdUpdateAction
  mdSubBookTypeOptional : BitVec 8
  mdEntryType : MdEntryType
  mdEntryId : Alpha 20
  securityId : Alpha 10
  mdEntryPx : BitVec 64
  mdEntrySize : BitVec 64
  mdEntryTime : BitVec 64
  numberOfOrders : BitVec 32
  mdEntryPositionNo : BitVec 32
  mdPriceLevel : BitVec 32
  aggressorSide : AggressorSide
  screenedMdType : BitVec 8
  ordPFill : BitVec 8
  mdEntryCalculationPeriod : BitVec 32
  mdEntryClosingTime : BitVec 64
  creditCode : Alpha 4
  marketDataIncrementalRefreshMessagePartiesGroups : MarketDataIncrementalRefreshMessagePartiesGroups
  deriving DecidableEq, Repr

namespace MarketDataIncrementalRefreshMessageMDIncGrpGroup

def encode (message : MarketDataIncrementalRefreshMessageMDIncGrpGroup) : List UInt8 :=
  MdUpdateAction.encode message.mdUpdateAction
    ++ (encodeUInt 1 message.mdSubBookTypeOptional
    ++ (MdEntryType.encode message.mdEntryType
    ++ (Alpha.encode message.mdEntryId
    ++ (Alpha.encode message.securityId
    ++ (encodeUInt 8 message.mdEntryPx
    ++ (encodeUInt 8 message.mdEntrySize
    ++ (encodeUInt 8 message.mdEntryTime
    ++ (encodeUInt 4 message.numberOfOrders
    ++ (encodeUInt 4 message.mdEntryPositionNo
    ++ (encodeUInt 4 message.mdPriceLevel
    ++ (AggressorSide.encode message.aggressorSide
    ++ (encodeUInt 1 message.screenedMdType
    ++ (encodeUInt 1 message.ordPFill
    ++ (encodeUInt 4 message.mdEntryCalculationPeriod
    ++ (encodeUInt 8 message.mdEntryClosingTime
    ++ (Alpha.encode message.creditCode
    ++ (MarketDataIncrementalRefreshMessagePartiesGroups.encode message.marketDataIncrementalRefreshMessagePartiesGroups)))))))))))))))))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalRefreshMessageMDIncGrpGroup × List UInt8) := do
  let (mdUpdateAction, bytes) ← MdUpdateAction.decode bytes
  let (mdSubBookTypeOptional, bytes) ← decodeUInt 1 bytes
  let (mdEntryType, bytes) ← MdEntryType.decode bytes
  let (mdEntryId, bytes) ← Alpha.decode 20 bytes
  let (securityId, bytes) ← Alpha.decode 10 bytes
  let (mdEntryPx, bytes) ← decodeUInt 8 bytes
  let (mdEntrySize, bytes) ← decodeUInt 8 bytes
  let (mdEntryTime, bytes) ← decodeUInt 8 bytes
  let (numberOfOrders, bytes) ← decodeUInt 4 bytes
  let (mdEntryPositionNo, bytes) ← decodeUInt 4 bytes
  let (mdPriceLevel, bytes) ← decodeUInt 4 bytes
  let (aggressorSide, bytes) ← AggressorSide.decode bytes
  let (screenedMdType, bytes) ← decodeUInt 1 bytes
  let (ordPFill, bytes) ← decodeUInt 1 bytes
  let (mdEntryCalculationPeriod, bytes) ← decodeUInt 4 bytes
  let (mdEntryClosingTime, bytes) ← decodeUInt 8 bytes
  let (creditCode, bytes) ← Alpha.decode 4 bytes
  let (marketDataIncrementalRefreshMessagePartiesGroups, bytes) ← MarketDataIncrementalRefreshMessagePartiesGroups.decode bytes
  pure ({ mdUpdateAction, mdSubBookTypeOptional, mdEntryType, mdEntryId, securityId, mdEntryPx, mdEntrySize, mdEntryTime, numberOfOrders, mdEntryPositionNo, mdPriceLevel, aggressorSide, screenedMdType, ordPFill, mdEntryCalculationPeriod, mdEntryClosingTime, creditCode, marketDataIncrementalRefreshMessagePartiesGroups }, bytes)

theorem encode_length_pos (message : MarketDataIncrementalRefreshMessageMDIncGrpGroup) : (encode message).length > 0 := by
  unfold encode
  simp only [MdUpdateAction.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalRefreshMessageMDIncGrpGroup) : (encode message).length ≤ 655446 := by
  have bound_marketDataIncrementalRefreshMessagePartiesGroups := MarketDataIncrementalRefreshMessagePartiesGroups.encode_length_le message.marketDataIncrementalRefreshMessagePartiesGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, MdUpdateAction.encode_length, encodeUInt_length, MdEntryType.encode_length, Alpha.encode_length, AggressorSide.encode_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalRefreshMessageMDIncGrpGroup) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, MdUpdateAction.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, MdEntryType.decode_encode, some_bind]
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
  rw [List.append_assoc, AggressorSide.decode_encode, some_bind]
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
  rw [MarketDataIncrementalRefreshMessagePartiesGroups.decode_encode, some_bind]
  rfl

end MarketDataIncrementalRefreshMessageMDIncGrpGroup

/-- Market Data Incremental Refresh Message M D Inc Grp Groups -/
structure MarketDataIncrementalRefreshMessageMDIncGrpGroups where
  blockLength : BitVec 16
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  marketDataIncrementalRefreshMessageMDIncGrpGroup : Bounded 2 MarketDataIncrementalRefreshMessageMDIncGrpGroup
  deriving DecidableEq, Repr

namespace MarketDataIncrementalRefreshMessageMDIncGrpGroups

def encode (message : MarketDataIncrementalRefreshMessageMDIncGrpGroups) : List UInt8 :=
  encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (BitVec.ofNat (8 * 2) message.marketDataIncrementalRefreshMessageMDIncGrpGroup.val.length)
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (encodeMany MarketDataIncrementalRefreshMessageMDIncGrpGroup.encode message.marketDataIncrementalRefreshMessageMDIncGrpGroup.val))))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalRefreshMessageMDIncGrpGroups × List UInt8) := do
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (numInGroup, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (marketDataIncrementalRefreshMessageMDIncGrpGroup_, bytes) ← decodeMany MarketDataIncrementalRefreshMessageMDIncGrpGroup.decode numInGroup.toNat bytes
  if fits_marketDataIncrementalRefreshMessageMDIncGrpGroup : marketDataIncrementalRefreshMessageMDIncGrpGroup_.length < 256 ^ 2 then
    pure ({ blockLength, numGroups, numVarDataFields, marketDataIncrementalRefreshMessageMDIncGrpGroup := ⟨marketDataIncrementalRefreshMessageMDIncGrpGroup_, fits_marketDataIncrementalRefreshMessageMDIncGrpGroup⟩ }, bytes)
  else none

theorem encode_length_pos (message : MarketDataIncrementalRefreshMessageMDIncGrpGroups) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalRefreshMessageMDIncGrpGroups) : (encode message).length ≤ 42954653618 := by
  have bound_marketDataIncrementalRefreshMessageMDIncGrpGroup := message.marketDataIncrementalRefreshMessageMDIncGrpGroup.length_lt
  have bound_marketDataIncrementalRefreshMessageMDIncGrpGroup_items := encodeMany_length_le MarketDataIncrementalRefreshMessageMDIncGrpGroup.encode 655446 MarketDataIncrementalRefreshMessageMDIncGrpGroup.encode_length_le message.marketDataIncrementalRefreshMessageMDIncGrpGroup.val
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalRefreshMessageMDIncGrpGroups) (rest : List UInt8) :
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
  rw [decodeMany_bounded 2 MarketDataIncrementalRefreshMessageMDIncGrpGroup.encode MarketDataIncrementalRefreshMessageMDIncGrpGroup.decode MarketDataIncrementalRefreshMessageMDIncGrpGroup.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDataIncrementalRefreshMessageMDIncGrpGroup.length_lt]
  rfl

end MarketDataIncrementalRefreshMessageMDIncGrpGroups

/-- Market Data Incremental Refresh Message -/
structure MarketDataIncrementalRefreshMessage where
  applId : Alpha 8
  bookStateId : BitVec 64
  conflationIdOptional : BitVec 64
  creditStateId : BitVec 64
  messageEventSource : BitVec 8
  marketDataIncrementalRefreshMessageMDIncGrpGroups : MarketDataIncrementalRefreshMessageMDIncGrpGroups
  deriving DecidableEq, Repr

namespace MarketDataIncrementalRefreshMessage

def encode (message : MarketDataIncrementalRefreshMessage) : List UInt8 :=
  Alpha.encode message.applId
    ++ (encodeUInt 8 message.bookStateId
    ++ (encodeUInt 8 message.conflationIdOptional
    ++ (encodeUInt 8 message.creditStateId
    ++ (encodeUInt 1 message.messageEventSource
    ++ (MarketDataIncrementalRefreshMessageMDIncGrpGroups.encode message.marketDataIncrementalRefreshMessageMDIncGrpGroups)))))

def decode (bytes : List UInt8) : Option (MarketDataIncrementalRefreshMessage × List UInt8) := do
  let (applId, bytes) ← Alpha.decode 8 bytes
  let (bookStateId, bytes) ← decodeUInt 8 bytes
  let (conflationIdOptional, bytes) ← decodeUInt 8 bytes
  let (creditStateId, bytes) ← decodeUInt 8 bytes
  let (messageEventSource, bytes) ← decodeUInt 1 bytes
  let (marketDataIncrementalRefreshMessageMDIncGrpGroups, bytes) ← MarketDataIncrementalRefreshMessageMDIncGrpGroups.decode bytes
  pure ({ applId, bookStateId, conflationIdOptional, creditStateId, messageEventSource, marketDataIncrementalRefreshMessageMDIncGrpGroups }, bytes)

theorem encode_length_pos (message : MarketDataIncrementalRefreshMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [Alpha.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : MarketDataIncrementalRefreshMessage) : (encode message).length ≤ 42954653651 := by
  have bound_marketDataIncrementalRefreshMessageMDIncGrpGroups := MarketDataIncrementalRefreshMessageMDIncGrpGroups.encode_length_le message.marketDataIncrementalRefreshMessageMDIncGrpGroups
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, Alpha.encode_length, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : MarketDataIncrementalRefreshMessage) (rest : List UInt8) :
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
  rw [MarketDataIncrementalRefreshMessageMDIncGrpGroups.decode_encode, some_bind]
  rfl

end MarketDataIncrementalRefreshMessage

/-- Security Status Message: 37 bytes -/
structure SecurityStatusMessage where
  transactTime : BitVec 64
  applId : Alpha 8
  applSeqNo : BitVec 64
  securityId : Alpha 10
  mdSecurityTradingStatus : BitVec 8
  mdSubBookType : BitVec 8
  mdHaltReason : BitVec 8
  deriving DecidableEq, Repr

namespace SecurityStatusMessage

def encode (message : SecurityStatusMessage) : List UInt8 :=
  encodeUInt 8 message.transactTime
    ++ (Alpha.encode message.applId
    ++ (encodeUInt 8 message.applSeqNo
    ++ (Alpha.encode message.securityId
    ++ (encodeUInt 1 message.mdSecurityTradingStatus
    ++ (encodeUInt 1 message.mdSubBookType
    ++ (encodeUInt 1 message.mdHaltReason))))))

def decode (bytes : List UInt8) : Option (SecurityStatusMessage × List UInt8) := do
  let (transactTime, bytes) ← decodeUInt 8 bytes
  let (applId, bytes) ← Alpha.decode 8 bytes
  let (applSeqNo, bytes) ← decodeUInt 8 bytes
  let (securityId, bytes) ← Alpha.decode 10 bytes
  let (mdSecurityTradingStatus, bytes) ← decodeUInt 1 bytes
  let (mdSubBookType, bytes) ← decodeUInt 1 bytes
  let (mdHaltReason, bytes) ← decodeUInt 1 bytes
  pure ({ transactTime, applId, applSeqNo, securityId, mdSecurityTradingStatus, mdSubBookType, mdHaltReason }, bytes)

@[simp] theorem encode_length (message : SecurityStatusMessage) : (encode message).length = 37 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : SecurityStatusMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityStatusMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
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
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end SecurityStatusMessage

/-- Decryption Key -/
structure DecryptionKey where
  decryptionKeyData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace DecryptionKey

def encode (message : DecryptionKey) : List UInt8 :=
  encodeUInt 2 (BitVec.ofNat (8 * 2) message.decryptionKeyData.val.length)
    ++ (encodeMany Byte.encode message.decryptionKeyData.val)

def decode (bytes : List UInt8) : Option (DecryptionKey × List UInt8) := do
  let (decryptionKeyLength, bytes) ← decodeUInt 2 bytes
  let (decryptionKeyData_, bytes) ← decodeMany Byte.decode decryptionKeyLength.toNat bytes
  if fits_decryptionKeyData : decryptionKeyData_.length < 256 ^ 2 then
    pure ({ decryptionKeyData := ⟨decryptionKeyData_, fits_decryptionKeyData⟩ }, bytes)
  else none

theorem encode_length_pos (message : DecryptionKey) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : DecryptionKey) : (encode message).length ≤ 65537 := by
  have bound_decryptionKeyData := message.decryptionKeyData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : DecryptionKey) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.decryptionKeyData.length_lt]
  rfl

end DecryptionKey

/-- End Of Conflation Message -/
structure EndOfConflationMessage where
  conflationId : BitVec 64
  decryptionKey : DecryptionKey
  deriving DecidableEq, Repr

namespace EndOfConflationMessage

def encode (message : EndOfConflationMessage) : List UInt8 :=
  encodeUInt 8 message.conflationId
    ++ (DecryptionKey.encode message.decryptionKey)

def decode (bytes : List UInt8) : Option (EndOfConflationMessage × List UInt8) := do
  let (conflationId, bytes) ← decodeUInt 8 bytes
  let (decryptionKey, bytes) ← DecryptionKey.decode bytes
  pure ({ conflationId, decryptionKey }, bytes)

theorem encode_length_pos (message : EndOfConflationMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : EndOfConflationMessage) : (encode message).length ≤ 65545 := by
  have bound_decryptionKey := DecryptionKey.encode_length_le message.decryptionKey
  unfold encode
  simp only [List.length_append, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : EndOfConflationMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [DecryptionKey.decode_encode, some_bind]
  rfl

end EndOfConflationMessage

/-- Encrypted Payload -/
structure EncryptedPayload where
  encryptedPayloadData : Bounded 2 UInt8
  deriving DecidableEq, Repr

namespace EncryptedPayload

def encode (message : EncryptedPayload) : List UInt8 :=
  encodeUInt 2 (BitVec.ofNat (8 * 2) message.encryptedPayloadData.val.length)
    ++ (encodeMany Byte.encode message.encryptedPayloadData.val)

def decode (bytes : List UInt8) : Option (EncryptedPayload × List UInt8) := do
  let (encryptedPayloadLength, bytes) ← decodeUInt 2 bytes
  let (encryptedPayloadData_, bytes) ← decodeMany Byte.decode encryptedPayloadLength.toNat bytes
  if fits_encryptedPayloadData : encryptedPayloadData_.length < 256 ^ 2 then
    pure ({ encryptedPayloadData := ⟨encryptedPayloadData_, fits_encryptedPayloadData⟩ }, bytes)
  else none

theorem encode_length_pos (message : EncryptedPayload) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : EncryptedPayload) : (encode message).length ≤ 65537 := by
  have bound_encryptedPayloadData := message.encryptedPayloadData.length_lt
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeMany_length_const Byte.encode 1 Byte.encode_length]
  omega

@[simp] theorem decode_encode (message : EncryptedPayload) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 2 Byte.encode Byte.decode Byte.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.encryptedPayloadData.length_lt]
  rfl

end EncryptedPayload

/-- Encrypted Wrap Message -/
structure EncryptedWrapMessage where
  nonce : BitVec 128
  encryptionType : BitVec 8
  conflationId : BitVec 64
  encryptedPayload : EncryptedPayload
  deriving DecidableEq, Repr

namespace EncryptedWrapMessage

def encode (message : EncryptedWrapMessage) : List UInt8 :=
  encodeUInt 16 message.nonce
    ++ (encodeUInt 1 message.encryptionType
    ++ (encodeUInt 8 message.conflationId
    ++ (EncryptedPayload.encode message.encryptedPayload)))

def decode (bytes : List UInt8) : Option (EncryptedWrapMessage × List UInt8) := do
  let (nonce, bytes) ← decodeUInt 16 bytes
  let (encryptionType, bytes) ← decodeUInt 1 bytes
  let (conflationId, bytes) ← decodeUInt 8 bytes
  let (encryptedPayload, bytes) ← EncryptedPayload.decode bytes
  pure ({ nonce, encryptionType, conflationId, encryptedPayload }, bytes)

theorem encode_length_pos (message : EncryptedWrapMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUInt_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : EncryptedWrapMessage) : (encode message).length ≤ 65562 := by
  have bound_encryptedPayload := EncryptedPayload.encode_length_le message.encryptedPayload
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUInt_length]
  omega

@[simp] theorem decode_encode (message : EncryptedWrapMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [EncryptedPayload.decode_encode, some_bind]
  rfl

end EncryptedWrapMessage

/-- Any Payload, selected by Template Id -/
inductive Payload where
  | negotiateMessage (message : NegotiateMessage) -- 500
  | establishMessage (message : EstablishMessage) -- 501
  | sessionRejectMessage (message : SessionRejectMessage) -- 502
  | terminateMessage (message : TerminateMessage) -- 503
  | heartbeatMessage (message : HeartbeatMessage) -- 504
  | topicMessage (message : TopicMessage) -- 510
  | contextMessage (message : ContextMessage) -- 511
  | finishedSendingMessage (message : FinishedSendingMessage) -- 512
  | securityDefinitionRequestMessage (message : SecurityDefinitionRequestMessage) -- 2
  | marketDataRequestMessage (message : MarketDataRequestMessage) -- 3
  | marketDataRequestRejectionMessage (message : MarketDataRequestRejectionMessage) -- 6
  | securityDefinitionMessage (message : SecurityDefinitionMessage) -- 7
  | marketDataSnapshotFullRefreshMessage (message : MarketDataSnapshotFullRefreshMessage) -- 8
  | marketDataIncrementalRefreshMessage (message : MarketDataIncrementalRefreshMessage) -- 9
  | securityStatusMessage (message : SecurityStatusMessage) -- 10
  | endOfConflationMessage (message : EndOfConflationMessage) -- 11
  | encryptedWrapMessage (message : EncryptedWrapMessage) -- 12
  deriving DecidableEq, Repr

namespace Payload

/-- The Template Id each message is sent under -/
def tag : Payload → BitVec 16
  | .negotiateMessage _ => 500
  | .establishMessage _ => 501
  | .sessionRejectMessage _ => 502
  | .terminateMessage _ => 503
  | .heartbeatMessage _ => 504
  | .topicMessage _ => 510
  | .contextMessage _ => 511
  | .finishedSendingMessage _ => 512
  | .securityDefinitionRequestMessage _ => 2
  | .marketDataRequestMessage _ => 3
  | .marketDataRequestRejectionMessage _ => 6
  | .securityDefinitionMessage _ => 7
  | .marketDataSnapshotFullRefreshMessage _ => 8
  | .marketDataIncrementalRefreshMessage _ => 9
  | .securityStatusMessage _ => 10
  | .endOfConflationMessage _ => 11
  | .encryptedWrapMessage _ => 12

def encode : Payload → List UInt8
  | .negotiateMessage message => NegotiateMessage.encode message
  | .establishMessage message => EstablishMessage.encode message
  | .sessionRejectMessage message => SessionRejectMessage.encode message
  | .terminateMessage message => TerminateMessage.encode message
  | .heartbeatMessage message => HeartbeatMessage.encode message
  | .topicMessage message => TopicMessage.encode message
  | .contextMessage message => ContextMessage.encode message
  | .finishedSendingMessage message => FinishedSendingMessage.encode message
  | .securityDefinitionRequestMessage message => SecurityDefinitionRequestMessage.encode message
  | .marketDataRequestMessage message => MarketDataRequestMessage.encode message
  | .marketDataRequestRejectionMessage message => MarketDataRequestRejectionMessage.encode message
  | .securityDefinitionMessage message => SecurityDefinitionMessage.encode message
  | .marketDataSnapshotFullRefreshMessage message => MarketDataSnapshotFullRefreshMessage.encode message
  | .marketDataIncrementalRefreshMessage message => MarketDataIncrementalRefreshMessage.encode message
  | .securityStatusMessage message => SecurityStatusMessage.encode message
  | .endOfConflationMessage message => EndOfConflationMessage.encode message
  | .encryptedWrapMessage message => EncryptedWrapMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 42954653651 := by
  cases message with
  | negotiateMessage inner =>
    simp only [encode, NegotiateMessage.encode_length]
    omega
  | establishMessage inner =>
    simp only [encode, EstablishMessage.encode_length]
    omega
  | sessionRejectMessage inner =>
    have bound_inner := SessionRejectMessage.encode_length_le inner
    simp only [encode]
    omega
  | terminateMessage inner =>
    have bound_inner := TerminateMessage.encode_length_le inner
    simp only [encode]
    omega
  | heartbeatMessage inner =>
    simp only [encode, HeartbeatMessage.encode_length]
    omega
  | topicMessage inner =>
    simp only [encode, TopicMessage.encode_length]
    omega
  | contextMessage inner =>
    simp only [encode, ContextMessage.encode_length]
    omega
  | finishedSendingMessage inner =>
    simp only [encode, FinishedSendingMessage.encode_length]
    omega
  | securityDefinitionRequestMessage inner =>
    simp only [encode, SecurityDefinitionRequestMessage.encode_length]
    omega
  | marketDataRequestMessage inner =>
    have bound_inner := MarketDataRequestMessage.encode_length_le inner
    simp only [encode]
    omega
  | marketDataRequestRejectionMessage inner =>
    have bound_inner := MarketDataRequestRejectionMessage.encode_length_le inner
    simp only [encode]
    omega
  | securityDefinitionMessage inner =>
    have bound_inner := SecurityDefinitionMessage.encode_length_le inner
    simp only [encode]
    omega
  | marketDataSnapshotFullRefreshMessage inner =>
    have bound_inner := MarketDataSnapshotFullRefreshMessage.encode_length_le inner
    simp only [encode]
    omega
  | marketDataIncrementalRefreshMessage inner =>
    have bound_inner := MarketDataIncrementalRefreshMessage.encode_length_le inner
    simp only [encode]
    omega
  | securityStatusMessage inner =>
    simp only [encode, SecurityStatusMessage.encode_length]
    omega
  | endOfConflationMessage inner =>
    have bound_inner := EndOfConflationMessage.encode_length_le inner
    simp only [encode]
    omega
  | encryptedWrapMessage inner =>
    have bound_inner := EncryptedWrapMessage.encode_length_le inner
    simp only [encode]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 500 then (NegotiateMessage.decode bytes).map fun (message, rest) => (.negotiateMessage message, rest)
  else if tag = 501 then (EstablishMessage.decode bytes).map fun (message, rest) => (.establishMessage message, rest)
  else if tag = 502 then (SessionRejectMessage.decode bytes).map fun (message, rest) => (.sessionRejectMessage message, rest)
  else if tag = 503 then (TerminateMessage.decode bytes).map fun (message, rest) => (.terminateMessage message, rest)
  else if tag = 504 then (HeartbeatMessage.decode bytes).map fun (message, rest) => (.heartbeatMessage message, rest)
  else if tag = 510 then (TopicMessage.decode bytes).map fun (message, rest) => (.topicMessage message, rest)
  else if tag = 511 then (ContextMessage.decode bytes).map fun (message, rest) => (.contextMessage message, rest)
  else if tag = 512 then (FinishedSendingMessage.decode bytes).map fun (message, rest) => (.finishedSendingMessage message, rest)
  else if tag = 2 then (SecurityDefinitionRequestMessage.decode bytes).map fun (message, rest) => (.securityDefinitionRequestMessage message, rest)
  else if tag = 3 then (MarketDataRequestMessage.decode bytes).map fun (message, rest) => (.marketDataRequestMessage message, rest)
  else if tag = 6 then (MarketDataRequestRejectionMessage.decode bytes).map fun (message, rest) => (.marketDataRequestRejectionMessage message, rest)
  else if tag = 7 then (SecurityDefinitionMessage.decode bytes).map fun (message, rest) => (.securityDefinitionMessage message, rest)
  else if tag = 8 then (MarketDataSnapshotFullRefreshMessage.decode bytes).map fun (message, rest) => (.marketDataSnapshotFullRefreshMessage message, rest)
  else if tag = 9 then (MarketDataIncrementalRefreshMessage.decode bytes).map fun (message, rest) => (.marketDataIncrementalRefreshMessage message, rest)
  else if tag = 10 then (SecurityStatusMessage.decode bytes).map fun (message, rest) => (.securityStatusMessage message, rest)
  else if tag = 11 then (EndOfConflationMessage.decode bytes).map fun (message, rest) => (.endOfConflationMessage message, rest)
  else if tag = 12 then (EncryptedWrapMessage.decode bytes).map fun (message, rest) => (.encryptedWrapMessage message, rest)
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
  numGroups : BitVec 16
  numVarDataFields : BitVec 16
  payload : Payload
  deriving DecidableEq, Repr

namespace Message

def encodeBody (message : Message) : List UInt8 :=
  encodeUInt 2 message.encodingType
    ++ (encodeUInt 2 message.blockLength
    ++ (encodeUInt 2 (Payload.tag message.payload)
    ++ (encodeUInt 2 message.schemaId
    ++ (encodeUInt 2 message.version
    ++ (encodeUInt 2 message.numGroups
    ++ (encodeUInt 2 message.numVarDataFields
    ++ (Payload.encode message.payload)))))))

def decodeBody (bytes : List UInt8) : Option (Message × List UInt8) := do
  let (encodingType, bytes) ← decodeUInt 2 bytes
  let (blockLength, bytes) ← decodeUInt 2 bytes
  let (templateId, bytes) ← decodeUInt 2 bytes
  let (schemaId, bytes) ← decodeUInt 2 bytes
  let (version, bytes) ← decodeUInt 2 bytes
  let (numGroups, bytes) ← decodeUInt 2 bytes
  let (numVarDataFields, bytes) ← decodeUInt 2 bytes
  let (payload, bytes) ← Payload.decode templateId bytes
  pure ({ encodingType, blockLength, schemaId, version, numGroups, numVarDataFields, payload }, bytes)

theorem decodeBody_encodeBody (message : Message) (rest : List UInt8) :
    decodeBody (encodeBody message ++ rest) = some (message, rest) := by
  unfold decodeBody encodeBody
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
  rw [Payload.decode_encode, some_bind]
  rfl

/-- Size rule: Message Length counts the bytes after it plus 4, so it is written from the body; the body has no bound the prefix must fit, so it is read by its content and the prefix is not checked -/
def encode (message : Message) : List UInt8 :=
  encodeUInt 4 (BitVec.ofNat (8 * 4) ((encodeBody message).length + 4)) ++ encodeBody message

def decode (bytes : List UInt8) : Option (Message × List UInt8) := do
  let (_, bytes) ← decodeUInt 4 bytes
  decodeBody bytes

@[simp] theorem decode_encode (message : Message) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  exact decodeBody_encodeBody message rest

theorem encode_length_pos (message : Message) : (encode message).length > 0 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length]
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

end Omi.LsegNdfmatchingMarketdataSbeV16
