import Wire

/-!
# Box Options Market Binary Retransmission v1.0

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: Block Content Bit Field is a bit field set, proven as its 4 byte integer rather than bit by
bit

Note: Opening Price Bit Field is a bit field set, proven as its 1 byte integer rather than bit by
bit

Note: Market Level Bitfield is a bit field set, proven as its 1 byte integer rather than bit by bit

Note: Quote Indicator Bitfield is a bit field set, proven as its 1 byte integer rather than bit by
bit

Note: Group Trading Eligibility is a bit field set, proven as its 1 byte integer rather than bit by
bit

Note: Block's body has no bound its 2 byte Block Size must fit, so every message carries the proof
its own encoding fits: the record is its body with that proof, checked as the frame is read

License: MIT No Attribution
-/

namespace Omi.BoxBoxoptionsBinaryretransmissionBoxbinaryV10

/-- Line Name: one byte code -/
def LineName.codes : List UInt8 :=
  [0x31, 0x35, 0x43, 0x50, 0x44, 0x54, 0x4D]

inductive LineName where
  | topOfBook -- Top Of Book
  | marketDepth -- Market Depth
  | complex -- Complex
  | auction -- Auction
  | dictionary -- Dictionary
  | snapshotTopOfBook -- Snapshot Top Of Book
  | snapshotOfMarketDepth -- Snapshot Of Market Depth
  | unlisted (byte : { byte : UInt8 // byte ∉ LineName.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace LineName

def toByte : LineName → UInt8
  | .topOfBook => 0x31
  | .marketDepth => 0x35
  | .complex => 0x43
  | .auction => 0x50
  | .dictionary => 0x44
  | .snapshotTopOfBook => 0x54
  | .snapshotOfMarketDepth => 0x4D
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : LineName :=
  if byte = 0x31 then .topOfBook
  else if byte = 0x35 then .marketDepth
  else if byte = 0x43 then .complex
  else if byte = 0x50 then .auction
  else if byte = 0x44 then .dictionary
  else if byte = 0x54 then .snapshotTopOfBook
  else .snapshotOfMarketDepth

def ofByte (byte : UInt8) : LineName :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : LineName) : ofByte value.toByte = value := by
  cases value with
  | topOfBook => decide
  | marketDepth => decide
  | complex => decide
  | auction => decide
  | dictionary => decide
  | snapshotTopOfBook => decide
  | snapshotOfMarketDepth => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : LineName) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (LineName × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : LineName) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : LineName) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : LineName) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end LineName

/-- Trade Indicator Opra Code: one byte code -/
def TradeIndicatorOpraCode.codes : List UInt8 :=
  [0x49, 0x41, 0x42, 0x53, 0x61, 0x63, 0x65, 0x66, 0x67, 0x68, 0x69, 0x6A, 0x6C, 0x6D]

inductive TradeIndicatorOpraCode where
  | auto -- Auto
  | canc -- Canc
  | oseq -- Oseq
  | isoi -- Isoi
  | slan -- Slan
  | slcn -- Slcn
  | slft -- Slft
  | mlet -- Mlet
  | mlat -- Mlat
  | mlct -- Mlct
  | mlft -- Mlft
  | mesl -- Mesl
  | masl -- Masl
  | mfsl -- Mfsl
  | unlisted (byte : { byte : UInt8 // byte ∉ TradeIndicatorOpraCode.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TradeIndicatorOpraCode

def toByte : TradeIndicatorOpraCode → UInt8
  | .auto => 0x49
  | .canc => 0x41
  | .oseq => 0x42
  | .isoi => 0x53
  | .slan => 0x61
  | .slcn => 0x63
  | .slft => 0x65
  | .mlet => 0x66
  | .mlat => 0x67
  | .mlct => 0x68
  | .mlft => 0x69
  | .mesl => 0x6A
  | .masl => 0x6C
  | .mfsl => 0x6D
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TradeIndicatorOpraCode :=
  if byte = 0x49 then .auto
  else if byte = 0x41 then .canc
  else if byte = 0x42 then .oseq
  else if byte = 0x53 then .isoi
  else if byte = 0x61 then .slan
  else if byte = 0x63 then .slcn
  else if byte = 0x65 then .slft
  else if byte = 0x66 then .mlet
  else if byte = 0x67 then .mlat
  else if byte = 0x68 then .mlct
  else if byte = 0x69 then .mlft
  else if byte = 0x6A then .mesl
  else if byte = 0x6C then .masl
  else .mfsl

def ofByte (byte : UInt8) : TradeIndicatorOpraCode :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TradeIndicatorOpraCode) : ofByte value.toByte = value := by
  cases value with
  | auto => decide
  | canc => decide
  | oseq => decide
  | isoi => decide
  | slan => decide
  | slcn => decide
  | slft => decide
  | mlet => decide
  | mlat => decide
  | mlct => decide
  | mlft => decide
  | mesl => decide
  | masl => decide
  | mfsl => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TradeIndicatorOpraCode) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TradeIndicatorOpraCode × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TradeIndicatorOpraCode) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TradeIndicatorOpraCode) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TradeIndicatorOpraCode) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TradeIndicatorOpraCode

/-- Login Message: 32 bytes -/
structure LoginMessage where
  user : Alpha 16
  password : Alpha 16
  deriving DecidableEq, Repr

namespace LoginMessage

def encode (message : LoginMessage) : List UInt8 :=
  Alpha.encode message.user
    ++ (Alpha.encode message.password)

def decode (bytes : List UInt8) : Option (LoginMessage × List UInt8) := do
  let (user, bytes) ← Alpha.decode 16 bytes
  let (password, bytes) ← Alpha.decode 16 bytes
  pure ({ user, password }, bytes)

@[simp] theorem encode_length (message : LoginMessage) : (encode message).length = 32 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length]

theorem encode_length_pos (message : LoginMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : LoginMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end LoginMessage

/-- Login Acknowledgement Message: 0 bytes -/
structure LoginAcknowledgementMessage where
  deriving DecidableEq, Repr

namespace LoginAcknowledgementMessage

def encode (_ : LoginAcknowledgementMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (LoginAcknowledgementMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : LoginAcknowledgementMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : LoginAcknowledgementMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end LoginAcknowledgementMessage

/-- Logout Message: 0 bytes -/
structure LogoutMessage where
  deriving DecidableEq, Repr

namespace LogoutMessage

def encode (_ : LogoutMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (LogoutMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : LogoutMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : LogoutMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end LogoutMessage

/-- Logout Acknowledgement Message: 0 bytes -/
structure LogoutAcknowledgementMessage where
  deriving DecidableEq, Repr

namespace LogoutAcknowledgementMessage

def encode (_ : LogoutAcknowledgementMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (LogoutAcknowledgementMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : LogoutAcknowledgementMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : LogoutAcknowledgementMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end LogoutAcknowledgementMessage

/-- Retransmission Request Message: 24 bytes -/
structure RetransmissionRequestMessage where
  lineName : LineName
  filler7 : Alpha 7
  startMessageSequenceNumber : BitVec 64
  endMessageSequenceNumber : BitVec 64
  deriving DecidableEq, Repr

namespace RetransmissionRequestMessage

def encode (message : RetransmissionRequestMessage) : List UInt8 :=
  LineName.encode message.lineName
    ++ (Alpha.encode message.filler7
    ++ (encodeUIntLE 8 message.startMessageSequenceNumber
    ++ (encodeUIntLE 8 message.endMessageSequenceNumber)))

def decode (bytes : List UInt8) : Option (RetransmissionRequestMessage × List UInt8) := do
  let (lineName, bytes) ← LineName.decode bytes
  let (filler7, bytes) ← Alpha.decode 7 bytes
  let (startMessageSequenceNumber, bytes) ← decodeUIntLE 8 bytes
  let (endMessageSequenceNumber, bytes) ← decodeUIntLE 8 bytes
  pure ({ lineName, filler7, startMessageSequenceNumber, endMessageSequenceNumber }, bytes)

@[simp] theorem encode_length (message : RetransmissionRequestMessage) : (encode message).length = 24 := by
  unfold encode
  simp only [List.length_append, LineName.encode_length, Alpha.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : RetransmissionRequestMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : RetransmissionRequestMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, LineName.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end RetransmissionRequestMessage

/-- Retransmission Begin Message: 0 bytes -/
structure RetransmissionBeginMessage where
  deriving DecidableEq, Repr

namespace RetransmissionBeginMessage

def encode (_ : RetransmissionBeginMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (RetransmissionBeginMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : RetransmissionBeginMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : RetransmissionBeginMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end RetransmissionBeginMessage

/-- Retransmission End Message: 0 bytes -/
structure RetransmissionEndMessage where
  deriving DecidableEq, Repr

namespace RetransmissionEndMessage

def encode (_ : RetransmissionEndMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (RetransmissionEndMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : RetransmissionEndMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : RetransmissionEndMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end RetransmissionEndMessage

/-- Line: 16 bytes -/
structure Line where
  lineName : LineName
  filler7 : Alpha 7
  lastMessageSequenceNumber : BitVec 64
  deriving DecidableEq, Repr

namespace Line

def encode (message : Line) : List UInt8 :=
  LineName.encode message.lineName
    ++ (Alpha.encode message.filler7
    ++ (encodeUIntLE 8 message.lastMessageSequenceNumber))

def decode (bytes : List UInt8) : Option (Line × List UInt8) := do
  let (lineName, bytes) ← LineName.decode bytes
  let (filler7, bytes) ← Alpha.decode 7 bytes
  let (lastMessageSequenceNumber, bytes) ← decodeUIntLE 8 bytes
  pure ({ lineName, filler7, lastMessageSequenceNumber }, bytes)

@[simp] theorem encode_length (message : Line) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, LineName.encode_length, Alpha.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : Line) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Line) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, LineName.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end Line

/-- Retransmission Line Status Message -/
structure RetransmissionLineStatusMessage where
  filler7 : Alpha 7
  line : Bounded 1 Line
  deriving DecidableEq, Repr

namespace RetransmissionLineStatusMessage

def encode (message : RetransmissionLineStatusMessage) : List UInt8 :=
  Alpha.encode message.filler7
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.line.val.length)
    ++ (encodeMany Line.encode message.line.val))

def decode (bytes : List UInt8) : Option (RetransmissionLineStatusMessage × List UInt8) := do
  let (filler7, bytes) ← Alpha.decode 7 bytes
  let (numberOfLines, bytes) ← decodeUInt 1 bytes
  let (line_, bytes) ← decodeMany Line.decode numberOfLines.toNat bytes
  if fits_line : line_.length < 256 ^ 1 then
    pure ({ filler7, line := ⟨line_, fits_line⟩ }, bytes)
  else none

theorem encode_length_pos (message : RetransmissionLineStatusMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [Alpha.encode_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : RetransmissionLineStatusMessage) : (encode message).length ≤ 4088 := by
  have bound_line := message.line.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, Alpha.encode_length, encodeUInt_length, encodeMany_length_const Line.encode 16 Line.encode_length]
  omega

@[simp] theorem decode_encode (message : RetransmissionLineStatusMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Line.encode Line.decode Line.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.line.length_lt]
  rfl

end RetransmissionLineStatusMessage

/-- Heartbeat Message: 8 bytes -/
structure HeartbeatMessage where
  time : BitVec 64
  deriving DecidableEq, Repr

namespace HeartbeatMessage

def encode (message : HeartbeatMessage) : List UInt8 :=
  encodeUIntLE 8 message.time

def decode (bytes : List UInt8) : Option (HeartbeatMessage × List UInt8) := do
  let (time, bytes) ← decodeUIntLE 8 bytes
  pure ({ time }, bytes)

@[simp] theorem encode_length (message : HeartbeatMessage) : (encode message).length = 8 := by
  unfold encode
  simp only [encodeUIntLE_length]

theorem encode_length_pos (message : HeartbeatMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : HeartbeatMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end HeartbeatMessage

/-- End Of Transmission Message: 0 bytes -/
structure EndOfTransmissionMessage where
  deriving DecidableEq, Repr

namespace EndOfTransmissionMessage

def encode (_ : EndOfTransmissionMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (EndOfTransmissionMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : EndOfTransmissionMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : EndOfTransmissionMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end EndOfTransmissionMessage

/-- Error Message: 88 bytes -/
structure ErrorMessage where
  messageTypeInError : BitVec 8
  errorCode : BitVec 8
  filler6 : Alpha 6
  errorText : Alpha 80
  deriving DecidableEq, Repr

namespace ErrorMessage

def encode (message : ErrorMessage) : List UInt8 :=
  encodeUInt 1 message.messageTypeInError
    ++ (encodeUInt 1 message.errorCode
    ++ (Alpha.encode message.filler6
    ++ (Alpha.encode message.errorText)))

def decode (bytes : List UInt8) : Option (ErrorMessage × List UInt8) := do
  let (messageTypeInError, bytes) ← decodeUInt 1 bytes
  let (errorCode, bytes) ← decodeUInt 1 bytes
  let (filler6, bytes) ← Alpha.decode 6 bytes
  let (errorText, bytes) ← Alpha.decode 80 bytes
  pure ({ messageTypeInError, errorCode, filler6, errorText }, bytes)

@[simp] theorem encode_length (message : ErrorMessage) : (encode message).length = 88 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : ErrorMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ErrorMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end ErrorMessage

/-- Non Flex Option Instrument Message: 56 bytes -/
structure NonFlexOptionInstrumentMessage where
  productId : BitVec 32
  uniqueGroupId : BitVec 16
  group : Alpha 2
  instrumentId : Alpha 4
  rootSymbol : Alpha 6
  expirationYear : BitVec 16
  expirationMonth : BitVec 8
  expirationDay : BitVec 8
  callPutCode : BitVec 8
  optionType : BitVec 8
  strikePrice : BitVec 64
  underlyingSymbol : Alpha 10
  tickIncrementIndicator : Alpha 2
  postingAction : BitVec 8
  filler11 : Alpha 11
  deriving DecidableEq, Repr

namespace NonFlexOptionInstrumentMessage

def encode (message : NonFlexOptionInstrumentMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 2 message.uniqueGroupId
    ++ (Alpha.encode message.group
    ++ (Alpha.encode message.instrumentId
    ++ (Alpha.encode message.rootSymbol
    ++ (encodeUIntLE 2 message.expirationYear
    ++ (encodeUInt 1 message.expirationMonth
    ++ (encodeUInt 1 message.expirationDay
    ++ (encodeUInt 1 message.callPutCode
    ++ (encodeUInt 1 message.optionType
    ++ (encodeUIntLE 8 message.strikePrice
    ++ (Alpha.encode message.underlyingSymbol
    ++ (Alpha.encode message.tickIncrementIndicator
    ++ (encodeUInt 1 message.postingAction
    ++ (Alpha.encode message.filler11))))))))))))))

def decode (bytes : List UInt8) : Option (NonFlexOptionInstrumentMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (uniqueGroupId, bytes) ← decodeUIntLE 2 bytes
  let (group, bytes) ← Alpha.decode 2 bytes
  let (instrumentId, bytes) ← Alpha.decode 4 bytes
  let (rootSymbol, bytes) ← Alpha.decode 6 bytes
  let (expirationYear, bytes) ← decodeUIntLE 2 bytes
  let (expirationMonth, bytes) ← decodeUInt 1 bytes
  let (expirationDay, bytes) ← decodeUInt 1 bytes
  let (callPutCode, bytes) ← decodeUInt 1 bytes
  let (optionType, bytes) ← decodeUInt 1 bytes
  let (strikePrice, bytes) ← decodeUIntLE 8 bytes
  let (underlyingSymbol, bytes) ← Alpha.decode 10 bytes
  let (tickIncrementIndicator, bytes) ← Alpha.decode 2 bytes
  let (postingAction, bytes) ← decodeUInt 1 bytes
  let (filler11, bytes) ← Alpha.decode 11 bytes
  pure ({ productId, uniqueGroupId, group, instrumentId, rootSymbol, expirationYear, expirationMonth, expirationDay, callPutCode, optionType, strikePrice, underlyingSymbol, tickIncrementIndicator, postingAction, filler11 }, bytes)

@[simp] theorem encode_length (message : NonFlexOptionInstrumentMessage) : (encode message).length = 56 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : NonFlexOptionInstrumentMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : NonFlexOptionInstrumentMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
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
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end NonFlexOptionInstrumentMessage

/-- Flex Option Instrument Message: 56 bytes -/
structure FlexOptionInstrumentMessage where
  productId : BitVec 32
  uniqueGroupId : BitVec 16
  group : Alpha 2
  instrumentId : Alpha 4
  rootSymbol : Alpha 6
  expirationYear : BitVec 16
  expirationMonth : BitVec 8
  expirationDay : BitVec 8
  callPutCode : BitVec 8
  optionType : BitVec 8
  strikePrice : BitVec 64
  underlyingSymbol : Alpha 10
  tickIncrementIndicator : Alpha 2
  postingAction : BitVec 8
  filler11 : Alpha 11
  deriving DecidableEq, Repr

namespace FlexOptionInstrumentMessage

def encode (message : FlexOptionInstrumentMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 2 message.uniqueGroupId
    ++ (Alpha.encode message.group
    ++ (Alpha.encode message.instrumentId
    ++ (Alpha.encode message.rootSymbol
    ++ (encodeUIntLE 2 message.expirationYear
    ++ (encodeUInt 1 message.expirationMonth
    ++ (encodeUInt 1 message.expirationDay
    ++ (encodeUInt 1 message.callPutCode
    ++ (encodeUInt 1 message.optionType
    ++ (encodeUIntLE 8 message.strikePrice
    ++ (Alpha.encode message.underlyingSymbol
    ++ (Alpha.encode message.tickIncrementIndicator
    ++ (encodeUInt 1 message.postingAction
    ++ (Alpha.encode message.filler11))))))))))))))

def decode (bytes : List UInt8) : Option (FlexOptionInstrumentMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (uniqueGroupId, bytes) ← decodeUIntLE 2 bytes
  let (group, bytes) ← Alpha.decode 2 bytes
  let (instrumentId, bytes) ← Alpha.decode 4 bytes
  let (rootSymbol, bytes) ← Alpha.decode 6 bytes
  let (expirationYear, bytes) ← decodeUIntLE 2 bytes
  let (expirationMonth, bytes) ← decodeUInt 1 bytes
  let (expirationDay, bytes) ← decodeUInt 1 bytes
  let (callPutCode, bytes) ← decodeUInt 1 bytes
  let (optionType, bytes) ← decodeUInt 1 bytes
  let (strikePrice, bytes) ← decodeUIntLE 8 bytes
  let (underlyingSymbol, bytes) ← Alpha.decode 10 bytes
  let (tickIncrementIndicator, bytes) ← Alpha.decode 2 bytes
  let (postingAction, bytes) ← decodeUInt 1 bytes
  let (filler11, bytes) ← Alpha.decode 11 bytes
  pure ({ productId, uniqueGroupId, group, instrumentId, rootSymbol, expirationYear, expirationMonth, expirationDay, callPutCode, optionType, strikePrice, underlyingSymbol, tickIncrementIndicator, postingAction, filler11 }, bytes)

@[simp] theorem encode_length (message : FlexOptionInstrumentMessage) : (encode message).length = 56 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : FlexOptionInstrumentMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : FlexOptionInstrumentMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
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
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end FlexOptionInstrumentMessage

/-- Leg: 8 bytes -/
structure Leg where
  legProductId : BitVec 32
  legRatio : BitVec 32
  deriving DecidableEq, Repr

namespace Leg

def encode (message : Leg) : List UInt8 :=
  encodeUIntLE 4 message.legProductId
    ++ (encodeUIntLE 4 message.legRatio)

def decode (bytes : List UInt8) : Option (Leg × List UInt8) := do
  let (legProductId, bytes) ← decodeUIntLE 4 bytes
  let (legRatio, bytes) ← decodeUIntLE 4 bytes
  pure ({ legProductId, legRatio }, bytes)

@[simp] theorem encode_length (message : Leg) : (encode message).length = 8 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : Leg) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Leg) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end Leg

/-- Complex Non Flex Instrument Message -/
structure ComplexNonFlexInstrumentMessage where
  productId : BitVec 32
  group : Alpha 2
  instrumentId : Alpha 4
  complexInstrumentSymbol : Alpha 30
  minimumPriceLimit : BitVec 64
  maximumPriceLimit : BitVec 64
  tickIncrementIndicator : Alpha 2
  filler5 : Alpha 5
  leg : Bounded 1 Leg
  deriving DecidableEq, Repr

namespace ComplexNonFlexInstrumentMessage

def encode (message : ComplexNonFlexInstrumentMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (Alpha.encode message.group
    ++ (Alpha.encode message.instrumentId
    ++ (Alpha.encode message.complexInstrumentSymbol
    ++ (encodeUIntLE 8 message.minimumPriceLimit
    ++ (encodeUIntLE 8 message.maximumPriceLimit
    ++ (Alpha.encode message.tickIncrementIndicator
    ++ (Alpha.encode message.filler5
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.leg.val.length)
    ++ (encodeMany Leg.encode message.leg.val)))))))))

def decode (bytes : List UInt8) : Option (ComplexNonFlexInstrumentMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (group, bytes) ← Alpha.decode 2 bytes
  let (instrumentId, bytes) ← Alpha.decode 4 bytes
  let (complexInstrumentSymbol, bytes) ← Alpha.decode 30 bytes
  let (minimumPriceLimit, bytes) ← decodeUIntLE 8 bytes
  let (maximumPriceLimit, bytes) ← decodeUIntLE 8 bytes
  let (tickIncrementIndicator, bytes) ← Alpha.decode 2 bytes
  let (filler5, bytes) ← Alpha.decode 5 bytes
  let (numberOfLegs, bytes) ← decodeUInt 1 bytes
  let (leg_, bytes) ← decodeMany Leg.decode numberOfLegs.toNat bytes
  if fits_leg : leg_.length < 256 ^ 1 then
    pure ({ productId, group, instrumentId, complexInstrumentSymbol, minimumPriceLimit, maximumPriceLimit, tickIncrementIndicator, filler5, leg := ⟨leg_, fits_leg⟩ }, bytes)
  else none

theorem encode_length_pos (message : ComplexNonFlexInstrumentMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ComplexNonFlexInstrumentMessage) : (encode message).length ≤ 2104 := by
  have bound_leg := message.leg.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, Alpha.encode_length, encodeUInt_length, encodeMany_length_const Leg.encode 8 Leg.encode_length]
  omega

@[simp] theorem decode_encode (message : ComplexNonFlexInstrumentMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Leg.encode Leg.decode Leg.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.leg.length_lt]
  rfl

end ComplexNonFlexInstrumentMessage

/-- Complex Flex Instrument Message -/
structure ComplexFlexInstrumentMessage where
  productId : BitVec 32
  group : Alpha 2
  instrumentId : Alpha 4
  complexInstrumentSymbol : Alpha 30
  minimumPriceLimit : BitVec 64
  maximumPriceLimit : BitVec 64
  tickIncrementIndicator : Alpha 2
  filler5 : Alpha 5
  leg : Bounded 1 Leg
  deriving DecidableEq, Repr

namespace ComplexFlexInstrumentMessage

def encode (message : ComplexFlexInstrumentMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (Alpha.encode message.group
    ++ (Alpha.encode message.instrumentId
    ++ (Alpha.encode message.complexInstrumentSymbol
    ++ (encodeUIntLE 8 message.minimumPriceLimit
    ++ (encodeUIntLE 8 message.maximumPriceLimit
    ++ (Alpha.encode message.tickIncrementIndicator
    ++ (Alpha.encode message.filler5
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.leg.val.length)
    ++ (encodeMany Leg.encode message.leg.val)))))))))

def decode (bytes : List UInt8) : Option (ComplexFlexInstrumentMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (group, bytes) ← Alpha.decode 2 bytes
  let (instrumentId, bytes) ← Alpha.decode 4 bytes
  let (complexInstrumentSymbol, bytes) ← Alpha.decode 30 bytes
  let (minimumPriceLimit, bytes) ← decodeUIntLE 8 bytes
  let (maximumPriceLimit, bytes) ← decodeUIntLE 8 bytes
  let (tickIncrementIndicator, bytes) ← Alpha.decode 2 bytes
  let (filler5, bytes) ← Alpha.decode 5 bytes
  let (numberOfLegs, bytes) ← decodeUInt 1 bytes
  let (leg_, bytes) ← decodeMany Leg.decode numberOfLegs.toNat bytes
  if fits_leg : leg_.length < 256 ^ 1 then
    pure ({ productId, group, instrumentId, complexInstrumentSymbol, minimumPriceLimit, maximumPriceLimit, tickIncrementIndicator, filler5, leg := ⟨leg_, fits_leg⟩ }, bytes)
  else none

theorem encode_length_pos (message : ComplexFlexInstrumentMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ComplexFlexInstrumentMessage) : (encode message).length ≤ 2104 := by
  have bound_leg := message.leg.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, Alpha.encode_length, encodeUInt_length, encodeMany_length_const Leg.encode 8 Leg.encode_length]
  omega

@[simp] theorem decode_encode (message : ComplexFlexInstrumentMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 Leg.encode Leg.decode Leg.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.leg.length_lt]
  rfl

end ComplexFlexInstrumentMessage

/-- Option Opening Price Message: 48 bytes -/
structure OptionOpeningPriceMessage where
  productId : BitVec 32
  status : BitVec 8
  openingPriceBitField : BitVec 8
  filler2 : Alpha 2
  openingPrice : BitVec 64
  bidSizeLong : BitVec 32
  publicCustomerBidSize : BitVec 32
  marketOnOpeningBidSize : BitVec 32
  totalNumberOfBidOrders : BitVec 32
  askSizeLong : BitVec 32
  publicCustomerAskSize : BitVec 32
  marketOnOpeningAskSize : BitVec 32
  totalNumberOfAskOrders : BitVec 32
  deriving DecidableEq, Repr

namespace OptionOpeningPriceMessage

def encode (message : OptionOpeningPriceMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUInt 1 message.status
    ++ (encodeUIntLE 1 message.openingPriceBitField
    ++ (Alpha.encode message.filler2
    ++ (encodeUIntLE 8 message.openingPrice
    ++ (encodeUIntLE 4 message.bidSizeLong
    ++ (encodeUIntLE 4 message.publicCustomerBidSize
    ++ (encodeUIntLE 4 message.marketOnOpeningBidSize
    ++ (encodeUIntLE 4 message.totalNumberOfBidOrders
    ++ (encodeUIntLE 4 message.askSizeLong
    ++ (encodeUIntLE 4 message.publicCustomerAskSize
    ++ (encodeUIntLE 4 message.marketOnOpeningAskSize
    ++ (encodeUIntLE 4 message.totalNumberOfAskOrders))))))))))))

def decode (bytes : List UInt8) : Option (OptionOpeningPriceMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (openingPriceBitField, bytes) ← decodeUIntLE 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (openingPrice, bytes) ← decodeUIntLE 8 bytes
  let (bidSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (publicCustomerBidSize, bytes) ← decodeUIntLE 4 bytes
  let (marketOnOpeningBidSize, bytes) ← decodeUIntLE 4 bytes
  let (totalNumberOfBidOrders, bytes) ← decodeUIntLE 4 bytes
  let (askSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (publicCustomerAskSize, bytes) ← decodeUIntLE 4 bytes
  let (marketOnOpeningAskSize, bytes) ← decodeUIntLE 4 bytes
  let (totalNumberOfAskOrders, bytes) ← decodeUIntLE 4 bytes
  pure ({ productId, status, openingPriceBitField, filler2, openingPrice, bidSizeLong, publicCustomerBidSize, marketOnOpeningBidSize, totalNumberOfBidOrders, askSizeLong, publicCustomerAskSize, marketOnOpeningAskSize, totalNumberOfAskOrders }, bytes)

@[simp] theorem encode_length (message : OptionOpeningPriceMessage) : (encode message).length = 48 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : OptionOpeningPriceMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OptionOpeningPriceMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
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
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end OptionOpeningPriceMessage

/-- Market Depth Long Level: 40 bytes -/
structure MarketDepthLongLevel where
  marketLevel : BitVec 8
  marketLevelBitfield : BitVec 8
  filler6 : Alpha 6
  bidPriceLong : BitVec 64
  bidSizeLong : BitVec 32
  numberOfBidOrdersLong : BitVec 32
  askPriceLong : BitVec 64
  askSizeLong : BitVec 32
  numberOfAskOrdersLong : BitVec 32
  deriving DecidableEq, Repr

namespace MarketDepthLongLevel

def encode (message : MarketDepthLongLevel) : List UInt8 :=
  encodeUInt 1 message.marketLevel
    ++ (encodeUIntLE 1 message.marketLevelBitfield
    ++ (Alpha.encode message.filler6
    ++ (encodeUIntLE 8 message.bidPriceLong
    ++ (encodeUIntLE 4 message.bidSizeLong
    ++ (encodeUIntLE 4 message.numberOfBidOrdersLong
    ++ (encodeUIntLE 8 message.askPriceLong
    ++ (encodeUIntLE 4 message.askSizeLong
    ++ (encodeUIntLE 4 message.numberOfAskOrdersLong))))))))

def decode (bytes : List UInt8) : Option (MarketDepthLongLevel × List UInt8) := do
  let (marketLevel, bytes) ← decodeUInt 1 bytes
  let (marketLevelBitfield, bytes) ← decodeUIntLE 1 bytes
  let (filler6, bytes) ← Alpha.decode 6 bytes
  let (bidPriceLong, bytes) ← decodeUIntLE 8 bytes
  let (bidSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (numberOfBidOrdersLong, bytes) ← decodeUIntLE 4 bytes
  let (askPriceLong, bytes) ← decodeUIntLE 8 bytes
  let (askSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (numberOfAskOrdersLong, bytes) ← decodeUIntLE 4 bytes
  pure ({ marketLevel, marketLevelBitfield, filler6, bidPriceLong, bidSizeLong, numberOfBidOrdersLong, askPriceLong, askSizeLong, numberOfAskOrdersLong }, bytes)

@[simp] theorem encode_length (message : MarketDepthLongLevel) : (encode message).length = 40 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : MarketDepthLongLevel) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDepthLongLevel) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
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
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketDepthLongLevel

/-- Option Market Depth Long Message -/
structure OptionMarketDepthLongMessage where
  productId : BitVec 32
  status : BitVec 8
  filler2 : Alpha 2
  marketDepthLongLevel : Bounded 1 MarketDepthLongLevel
  deriving DecidableEq, Repr

namespace OptionMarketDepthLongMessage

def encode (message : OptionMarketDepthLongMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUInt 1 message.status
    ++ (Alpha.encode message.filler2
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.marketDepthLongLevel.val.length)
    ++ (encodeMany MarketDepthLongLevel.encode message.marketDepthLongLevel.val))))

def decode (bytes : List UInt8) : Option (OptionMarketDepthLongMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (numberOfLevels, bytes) ← decodeUInt 1 bytes
  let (marketDepthLongLevel_, bytes) ← decodeMany MarketDepthLongLevel.decode numberOfLevels.toNat bytes
  if fits_marketDepthLongLevel : marketDepthLongLevel_.length < 256 ^ 1 then
    pure ({ productId, status, filler2, marketDepthLongLevel := ⟨marketDepthLongLevel_, fits_marketDepthLongLevel⟩ }, bytes)
  else none

theorem encode_length_pos (message : OptionMarketDepthLongMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OptionMarketDepthLongMessage) : (encode message).length ≤ 10208 := by
  have bound_marketDepthLongLevel := message.marketDepthLongLevel.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, encodeMany_length_const MarketDepthLongLevel.encode 40 MarketDepthLongLevel.encode_length]
  omega

@[simp] theorem decode_encode (message : OptionMarketDepthLongMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 MarketDepthLongLevel.encode MarketDepthLongLevel.decode MarketDepthLongLevel.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDepthLongLevel.length_lt]
  rfl

end OptionMarketDepthLongMessage

/-- Complex Market Depth Long Message -/
structure ComplexMarketDepthLongMessage where
  productId : BitVec 32
  status : BitVec 8
  filler2 : Alpha 2
  marketDepthLongLevel : Bounded 1 MarketDepthLongLevel
  deriving DecidableEq, Repr

namespace ComplexMarketDepthLongMessage

def encode (message : ComplexMarketDepthLongMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUInt 1 message.status
    ++ (Alpha.encode message.filler2
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.marketDepthLongLevel.val.length)
    ++ (encodeMany MarketDepthLongLevel.encode message.marketDepthLongLevel.val))))

def decode (bytes : List UInt8) : Option (ComplexMarketDepthLongMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (numberOfLevels, bytes) ← decodeUInt 1 bytes
  let (marketDepthLongLevel_, bytes) ← decodeMany MarketDepthLongLevel.decode numberOfLevels.toNat bytes
  if fits_marketDepthLongLevel : marketDepthLongLevel_.length < 256 ^ 1 then
    pure ({ productId, status, filler2, marketDepthLongLevel := ⟨marketDepthLongLevel_, fits_marketDepthLongLevel⟩ }, bytes)
  else none

theorem encode_length_pos (message : ComplexMarketDepthLongMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : ComplexMarketDepthLongMessage) : (encode message).length ≤ 10208 := by
  have bound_marketDepthLongLevel := message.marketDepthLongLevel.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, encodeMany_length_const MarketDepthLongLevel.encode 40 MarketDepthLongLevel.encode_length]
  omega

@[simp] theorem decode_encode (message : ComplexMarketDepthLongMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 MarketDepthLongLevel.encode MarketDepthLongLevel.decode MarketDepthLongLevel.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDepthLongLevel.length_lt]
  rfl

end ComplexMarketDepthLongMessage

/-- Market Depth Short Level: 16 bytes -/
structure MarketDepthShortLevel where
  marketLevel : BitVec 8
  marketLevelBitfield : BitVec 8
  filler2 : Alpha 2
  bidPriceShort : BitVec 16
  bidSizeShort : BitVec 16
  numberOfBidOrdersShort : BitVec 16
  askPriceShort : BitVec 16
  askSizeShort : BitVec 16
  numberOfAskOrdersShort : BitVec 16
  deriving DecidableEq, Repr

namespace MarketDepthShortLevel

def encode (message : MarketDepthShortLevel) : List UInt8 :=
  encodeUInt 1 message.marketLevel
    ++ (encodeUIntLE 1 message.marketLevelBitfield
    ++ (Alpha.encode message.filler2
    ++ (encodeUIntLE 2 message.bidPriceShort
    ++ (encodeUIntLE 2 message.bidSizeShort
    ++ (encodeUIntLE 2 message.numberOfBidOrdersShort
    ++ (encodeUIntLE 2 message.askPriceShort
    ++ (encodeUIntLE 2 message.askSizeShort
    ++ (encodeUIntLE 2 message.numberOfAskOrdersShort))))))))

def decode (bytes : List UInt8) : Option (MarketDepthShortLevel × List UInt8) := do
  let (marketLevel, bytes) ← decodeUInt 1 bytes
  let (marketLevelBitfield, bytes) ← decodeUIntLE 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (bidPriceShort, bytes) ← decodeUIntLE 2 bytes
  let (bidSizeShort, bytes) ← decodeUIntLE 2 bytes
  let (numberOfBidOrdersShort, bytes) ← decodeUIntLE 2 bytes
  let (askPriceShort, bytes) ← decodeUIntLE 2 bytes
  let (askSizeShort, bytes) ← decodeUIntLE 2 bytes
  let (numberOfAskOrdersShort, bytes) ← decodeUIntLE 2 bytes
  pure ({ marketLevel, marketLevelBitfield, filler2, bidPriceShort, bidSizeShort, numberOfBidOrdersShort, askPriceShort, askSizeShort, numberOfAskOrdersShort }, bytes)

@[simp] theorem encode_length (message : MarketDepthShortLevel) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUInt_length, encodeUIntLE_length, Alpha.encode_length]

theorem encode_length_pos (message : MarketDepthShortLevel) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDepthShortLevel) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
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
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketDepthShortLevel

/-- Option Market Depth Short Message -/
structure OptionMarketDepthShortMessage where
  productId : BitVec 32
  status : BitVec 8
  filler2 : Alpha 2
  marketDepthShortLevel : Bounded 1 MarketDepthShortLevel
  deriving DecidableEq, Repr

namespace OptionMarketDepthShortMessage

def encode (message : OptionMarketDepthShortMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUInt 1 message.status
    ++ (Alpha.encode message.filler2
    ++ (encodeUInt 1 (BitVec.ofNat (8 * 1) message.marketDepthShortLevel.val.length)
    ++ (encodeMany MarketDepthShortLevel.encode message.marketDepthShortLevel.val))))

def decode (bytes : List UInt8) : Option (OptionMarketDepthShortMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (numberOfLevels, bytes) ← decodeUInt 1 bytes
  let (marketDepthShortLevel_, bytes) ← decodeMany MarketDepthShortLevel.decode numberOfLevels.toNat bytes
  if fits_marketDepthShortLevel : marketDepthShortLevel_.length < 256 ^ 1 then
    pure ({ productId, status, filler2, marketDepthShortLevel := ⟨marketDepthShortLevel_, fits_marketDepthShortLevel⟩ }, bytes)
  else none

theorem encode_length_pos (message : OptionMarketDepthShortMessage) : (encode message).length > 0 := by
  unfold encode
  simp only [encodeUIntLE_length, List.length_append, ← Nat.add_assoc]
  omega

/-- The most bytes an encoding can take -/
theorem encode_length_le (message : OptionMarketDepthShortMessage) : (encode message).length ≤ 4088 := by
  have bound_marketDepthShortLevel := message.marketDepthShortLevel.length_lt
  unfold encode
  simp only [List.length_append, ← Nat.add_assoc, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length, encodeMany_length_const MarketDepthShortLevel.encode 16 MarketDepthShortLevel.encode_length]
  omega

@[simp] theorem decode_encode (message : OptionMarketDepthShortMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [decodeMany_bounded 1 MarketDepthShortLevel.encode MarketDepthShortLevel.decode MarketDepthShortLevel.decode_encode, some_bind]
  dsimp only
  rw [dite_eq_left message.marketDepthShortLevel.length_lt]
  rfl

end OptionMarketDepthShortMessage

/-- Option 2 Sided Quote Long Message: 56 bytes -/
structure Option2SidedQuoteLongMessage where
  productId : BitVec 32
  status : BitVec 8
  quoteIndicatorBitfield : BitVec 8
  filler2 : Alpha 2
  bidPriceLong : BitVec 64
  bidSizeLong : BitVec 32
  bidPublicCustomerSizeLong : BitVec 32
  numberOfBidOrdersLong : BitVec 32
  filler4 : Alpha 4
  askPriceLong : BitVec 64
  askSizeLong : BitVec 32
  askPublicCustomerSizeLong : BitVec 32
  numberOfAskOrdersLong : BitVec 32
  secondFiller4 : Alpha 4
  deriving DecidableEq, Repr

namespace Option2SidedQuoteLongMessage

def encode (message : Option2SidedQuoteLongMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUInt 1 message.status
    ++ (encodeUIntLE 1 message.quoteIndicatorBitfield
    ++ (Alpha.encode message.filler2
    ++ (encodeUIntLE 8 message.bidPriceLong
    ++ (encodeUIntLE 4 message.bidSizeLong
    ++ (encodeUIntLE 4 message.bidPublicCustomerSizeLong
    ++ (encodeUIntLE 4 message.numberOfBidOrdersLong
    ++ (Alpha.encode message.filler4
    ++ (encodeUIntLE 8 message.askPriceLong
    ++ (encodeUIntLE 4 message.askSizeLong
    ++ (encodeUIntLE 4 message.askPublicCustomerSizeLong
    ++ (encodeUIntLE 4 message.numberOfAskOrdersLong
    ++ (Alpha.encode message.secondFiller4)))))))))))))

def decode (bytes : List UInt8) : Option (Option2SidedQuoteLongMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (quoteIndicatorBitfield, bytes) ← decodeUIntLE 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (bidPriceLong, bytes) ← decodeUIntLE 8 bytes
  let (bidSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (bidPublicCustomerSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (numberOfBidOrdersLong, bytes) ← decodeUIntLE 4 bytes
  let (filler4, bytes) ← Alpha.decode 4 bytes
  let (askPriceLong, bytes) ← decodeUIntLE 8 bytes
  let (askSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (askPublicCustomerSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (numberOfAskOrdersLong, bytes) ← decodeUIntLE 4 bytes
  let (secondFiller4, bytes) ← Alpha.decode 4 bytes
  pure ({ productId, status, quoteIndicatorBitfield, filler2, bidPriceLong, bidSizeLong, bidPublicCustomerSizeLong, numberOfBidOrdersLong, filler4, askPriceLong, askSizeLong, askPublicCustomerSizeLong, numberOfAskOrdersLong, secondFiller4 }, bytes)

@[simp] theorem encode_length (message : Option2SidedQuoteLongMessage) : (encode message).length = 56 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : Option2SidedQuoteLongMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Option2SidedQuoteLongMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end Option2SidedQuoteLongMessage

/-- Complex 2 Sided Quote Long Message: 56 bytes -/
structure Complex2SidedQuoteLongMessage where
  productId : BitVec 32
  status : BitVec 8
  quoteIndicatorBitfield : BitVec 8
  filler2 : Alpha 2
  bidPriceLong : BitVec 64
  bidSizeLong : BitVec 32
  bidPublicCustomerSizeLong : BitVec 32
  numberOfBidOrdersLong : BitVec 32
  filler4 : Alpha 4
  askPriceLong : BitVec 64
  askSizeLong : BitVec 32
  askPublicCustomerSizeLong : BitVec 32
  numberOfAskOrdersLong : BitVec 32
  secondFiller4 : Alpha 4
  deriving DecidableEq, Repr

namespace Complex2SidedQuoteLongMessage

def encode (message : Complex2SidedQuoteLongMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUInt 1 message.status
    ++ (encodeUIntLE 1 message.quoteIndicatorBitfield
    ++ (Alpha.encode message.filler2
    ++ (encodeUIntLE 8 message.bidPriceLong
    ++ (encodeUIntLE 4 message.bidSizeLong
    ++ (encodeUIntLE 4 message.bidPublicCustomerSizeLong
    ++ (encodeUIntLE 4 message.numberOfBidOrdersLong
    ++ (Alpha.encode message.filler4
    ++ (encodeUIntLE 8 message.askPriceLong
    ++ (encodeUIntLE 4 message.askSizeLong
    ++ (encodeUIntLE 4 message.askPublicCustomerSizeLong
    ++ (encodeUIntLE 4 message.numberOfAskOrdersLong
    ++ (Alpha.encode message.secondFiller4)))))))))))))

def decode (bytes : List UInt8) : Option (Complex2SidedQuoteLongMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (quoteIndicatorBitfield, bytes) ← decodeUIntLE 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (bidPriceLong, bytes) ← decodeUIntLE 8 bytes
  let (bidSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (bidPublicCustomerSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (numberOfBidOrdersLong, bytes) ← decodeUIntLE 4 bytes
  let (filler4, bytes) ← Alpha.decode 4 bytes
  let (askPriceLong, bytes) ← decodeUIntLE 8 bytes
  let (askSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (askPublicCustomerSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (numberOfAskOrdersLong, bytes) ← decodeUIntLE 4 bytes
  let (secondFiller4, bytes) ← Alpha.decode 4 bytes
  pure ({ productId, status, quoteIndicatorBitfield, filler2, bidPriceLong, bidSizeLong, bidPublicCustomerSizeLong, numberOfBidOrdersLong, filler4, askPriceLong, askSizeLong, askPublicCustomerSizeLong, numberOfAskOrdersLong, secondFiller4 }, bytes)

@[simp] theorem encode_length (message : Complex2SidedQuoteLongMessage) : (encode message).length = 56 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : Complex2SidedQuoteLongMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Complex2SidedQuoteLongMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end Complex2SidedQuoteLongMessage

/-- Option 2 Sided Quote Short Message: 24 bytes -/
structure Option2SidedQuoteShortMessage where
  productId : BitVec 32
  status : BitVec 8
  quoteIndicatorBitfield : BitVec 8
  filler2 : Alpha 2
  bidPriceShort : BitVec 16
  bidSizeShort : BitVec 16
  bidPublicCustomerSizeShort : BitVec 16
  numberOfBidOrdersShort : BitVec 16
  askPriceShort : BitVec 16
  askSizeShort : BitVec 16
  askPublicCustomerSizeShort : BitVec 16
  numberOfAskOrdersShort : BitVec 16
  deriving DecidableEq, Repr

namespace Option2SidedQuoteShortMessage

def encode (message : Option2SidedQuoteShortMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUInt 1 message.status
    ++ (encodeUIntLE 1 message.quoteIndicatorBitfield
    ++ (Alpha.encode message.filler2
    ++ (encodeUIntLE 2 message.bidPriceShort
    ++ (encodeUIntLE 2 message.bidSizeShort
    ++ (encodeUIntLE 2 message.bidPublicCustomerSizeShort
    ++ (encodeUIntLE 2 message.numberOfBidOrdersShort
    ++ (encodeUIntLE 2 message.askPriceShort
    ++ (encodeUIntLE 2 message.askSizeShort
    ++ (encodeUIntLE 2 message.askPublicCustomerSizeShort
    ++ (encodeUIntLE 2 message.numberOfAskOrdersShort)))))))))))

def decode (bytes : List UInt8) : Option (Option2SidedQuoteShortMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (quoteIndicatorBitfield, bytes) ← decodeUIntLE 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (bidPriceShort, bytes) ← decodeUIntLE 2 bytes
  let (bidSizeShort, bytes) ← decodeUIntLE 2 bytes
  let (bidPublicCustomerSizeShort, bytes) ← decodeUIntLE 2 bytes
  let (numberOfBidOrdersShort, bytes) ← decodeUIntLE 2 bytes
  let (askPriceShort, bytes) ← decodeUIntLE 2 bytes
  let (askSizeShort, bytes) ← decodeUIntLE 2 bytes
  let (askPublicCustomerSizeShort, bytes) ← decodeUIntLE 2 bytes
  let (numberOfAskOrdersShort, bytes) ← decodeUIntLE 2 bytes
  pure ({ productId, status, quoteIndicatorBitfield, filler2, bidPriceShort, bidSizeShort, bidPublicCustomerSizeShort, numberOfBidOrdersShort, askPriceShort, askSizeShort, askPublicCustomerSizeShort, numberOfAskOrdersShort }, bytes)

@[simp] theorem encode_length (message : Option2SidedQuoteShortMessage) : (encode message).length = 24 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : Option2SidedQuoteShortMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Option2SidedQuoteShortMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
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
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end Option2SidedQuoteShortMessage

/-- Option 1 Sided Quote Long Message: 32 bytes -/
structure Option1SidedQuoteLongMessage where
  productId : BitVec 32
  status : BitVec 8
  quoteIndicatorBitfield : BitVec 8
  filler1 : Alpha 1
  side : BitVec 8
  priceLong : BitVec 64
  sizeLong : BitVec 32
  customerSizeLong : BitVec 32
  numberOfOrdersLong : BitVec 32
  filler4 : Alpha 4
  deriving DecidableEq, Repr

namespace Option1SidedQuoteLongMessage

def encode (message : Option1SidedQuoteLongMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUInt 1 message.status
    ++ (encodeUIntLE 1 message.quoteIndicatorBitfield
    ++ (Alpha.encode message.filler1
    ++ (encodeUInt 1 message.side
    ++ (encodeUIntLE 8 message.priceLong
    ++ (encodeUIntLE 4 message.sizeLong
    ++ (encodeUIntLE 4 message.customerSizeLong
    ++ (encodeUIntLE 4 message.numberOfOrdersLong
    ++ (Alpha.encode message.filler4)))))))))

def decode (bytes : List UInt8) : Option (Option1SidedQuoteLongMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (quoteIndicatorBitfield, bytes) ← decodeUIntLE 1 bytes
  let (filler1, bytes) ← Alpha.decode 1 bytes
  let (side, bytes) ← decodeUInt 1 bytes
  let (priceLong, bytes) ← decodeUIntLE 8 bytes
  let (sizeLong, bytes) ← decodeUIntLE 4 bytes
  let (customerSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (numberOfOrdersLong, bytes) ← decodeUIntLE 4 bytes
  let (filler4, bytes) ← Alpha.decode 4 bytes
  pure ({ productId, status, quoteIndicatorBitfield, filler1, side, priceLong, sizeLong, customerSizeLong, numberOfOrdersLong, filler4 }, bytes)

@[simp] theorem encode_length (message : Option1SidedQuoteLongMessage) : (encode message).length = 32 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : Option1SidedQuoteLongMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Option1SidedQuoteLongMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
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
  rw [Alpha.decode_encode, some_bind]
  rfl

end Option1SidedQuoteLongMessage

/-- Complex 1 Sided Quote Long Message: 32 bytes -/
structure Complex1SidedQuoteLongMessage where
  productId : BitVec 32
  status : BitVec 8
  quoteIndicatorBitfield : BitVec 8
  filler1 : Alpha 1
  side : BitVec 8
  priceLong : BitVec 64
  sizeLong : BitVec 32
  customerSizeLong : BitVec 32
  numberOfOrdersLong : BitVec 32
  filler4 : Alpha 4
  deriving DecidableEq, Repr

namespace Complex1SidedQuoteLongMessage

def encode (message : Complex1SidedQuoteLongMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUInt 1 message.status
    ++ (encodeUIntLE 1 message.quoteIndicatorBitfield
    ++ (Alpha.encode message.filler1
    ++ (encodeUInt 1 message.side
    ++ (encodeUIntLE 8 message.priceLong
    ++ (encodeUIntLE 4 message.sizeLong
    ++ (encodeUIntLE 4 message.customerSizeLong
    ++ (encodeUIntLE 4 message.numberOfOrdersLong
    ++ (Alpha.encode message.filler4)))))))))

def decode (bytes : List UInt8) : Option (Complex1SidedQuoteLongMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (quoteIndicatorBitfield, bytes) ← decodeUIntLE 1 bytes
  let (filler1, bytes) ← Alpha.decode 1 bytes
  let (side, bytes) ← decodeUInt 1 bytes
  let (priceLong, bytes) ← decodeUIntLE 8 bytes
  let (sizeLong, bytes) ← decodeUIntLE 4 bytes
  let (customerSizeLong, bytes) ← decodeUIntLE 4 bytes
  let (numberOfOrdersLong, bytes) ← decodeUIntLE 4 bytes
  let (filler4, bytes) ← Alpha.decode 4 bytes
  pure ({ productId, status, quoteIndicatorBitfield, filler1, side, priceLong, sizeLong, customerSizeLong, numberOfOrdersLong, filler4 }, bytes)

@[simp] theorem encode_length (message : Complex1SidedQuoteLongMessage) : (encode message).length = 32 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : Complex1SidedQuoteLongMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Complex1SidedQuoteLongMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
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
  rw [Alpha.decode_encode, some_bind]
  rfl

end Complex1SidedQuoteLongMessage

/-- Option 1 Sided Quote Short Message: 16 bytes -/
structure Option1SidedQuoteShortMessage where
  productId : BitVec 32
  status : BitVec 8
  quoteIndicatorBitfield : BitVec 8
  filler1 : Alpha 1
  side : BitVec 8
  priceShort : BitVec 16
  sizeShort : BitVec 16
  customerSizeShort : BitVec 16
  numberOfOrdersShort : BitVec 16
  deriving DecidableEq, Repr

namespace Option1SidedQuoteShortMessage

def encode (message : Option1SidedQuoteShortMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUInt 1 message.status
    ++ (encodeUIntLE 1 message.quoteIndicatorBitfield
    ++ (Alpha.encode message.filler1
    ++ (encodeUInt 1 message.side
    ++ (encodeUIntLE 2 message.priceShort
    ++ (encodeUIntLE 2 message.sizeShort
    ++ (encodeUIntLE 2 message.customerSizeShort
    ++ (encodeUIntLE 2 message.numberOfOrdersShort))))))))

def decode (bytes : List UInt8) : Option (Option1SidedQuoteShortMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (quoteIndicatorBitfield, bytes) ← decodeUIntLE 1 bytes
  let (filler1, bytes) ← Alpha.decode 1 bytes
  let (side, bytes) ← decodeUInt 1 bytes
  let (priceShort, bytes) ← decodeUIntLE 2 bytes
  let (sizeShort, bytes) ← decodeUIntLE 2 bytes
  let (customerSizeShort, bytes) ← decodeUIntLE 2 bytes
  let (numberOfOrdersShort, bytes) ← decodeUIntLE 2 bytes
  pure ({ productId, status, quoteIndicatorBitfield, filler1, side, priceShort, sizeShort, customerSizeShort, numberOfOrdersShort }, bytes)

@[simp] theorem encode_length (message : Option1SidedQuoteShortMessage) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : Option1SidedQuoteShortMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : Option1SidedQuoteShortMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end Option1SidedQuoteShortMessage

/-- Option Request For Quote Message: 8 bytes -/
structure OptionRequestForQuoteMessage where
  productId : BitVec 32
  sizeLong : BitVec 32
  deriving DecidableEq, Repr

namespace OptionRequestForQuoteMessage

def encode (message : OptionRequestForQuoteMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 4 message.sizeLong)

def decode (bytes : List UInt8) : Option (OptionRequestForQuoteMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (sizeLong, bytes) ← decodeUIntLE 4 bytes
  pure ({ productId, sizeLong }, bytes)

@[simp] theorem encode_length (message : OptionRequestForQuoteMessage) : (encode message).length = 8 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : OptionRequestForQuoteMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OptionRequestForQuoteMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end OptionRequestForQuoteMessage

/-- Option Trade Message: 48 bytes -/
structure OptionTradeMessage where
  productId : BitVec 32
  tradeNumber : BitVec 32
  tradePrice : BitVec 64
  tradeVolume : BitVec 32
  tradeIndicatorOpraCode : TradeIndicatorOpraCode
  customerIndicator : BitVec 8
  filler2 : Alpha 2
  matchNumber : Alpha 8
  auctionId : BitVec 32
  filler12 : Alpha 12
  deriving DecidableEq, Repr

namespace OptionTradeMessage

def encode (message : OptionTradeMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 4 message.tradeNumber
    ++ (encodeUIntLE 8 message.tradePrice
    ++ (encodeUIntLE 4 message.tradeVolume
    ++ (TradeIndicatorOpraCode.encode message.tradeIndicatorOpraCode
    ++ (encodeUInt 1 message.customerIndicator
    ++ (Alpha.encode message.filler2
    ++ (Alpha.encode message.matchNumber
    ++ (encodeUIntLE 4 message.auctionId
    ++ (Alpha.encode message.filler12)))))))))

def decode (bytes : List UInt8) : Option (OptionTradeMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (tradeNumber, bytes) ← decodeUIntLE 4 bytes
  let (tradePrice, bytes) ← decodeUIntLE 8 bytes
  let (tradeVolume, bytes) ← decodeUIntLE 4 bytes
  let (tradeIndicatorOpraCode, bytes) ← TradeIndicatorOpraCode.decode bytes
  let (customerIndicator, bytes) ← decodeUInt 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (matchNumber, bytes) ← Alpha.decode 8 bytes
  let (auctionId, bytes) ← decodeUIntLE 4 bytes
  let (filler12, bytes) ← Alpha.decode 12 bytes
  pure ({ productId, tradeNumber, tradePrice, tradeVolume, tradeIndicatorOpraCode, customerIndicator, filler2, matchNumber, auctionId, filler12 }, bytes)

@[simp] theorem encode_length (message : OptionTradeMessage) : (encode message).length = 48 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, TradeIndicatorOpraCode.encode_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : OptionTradeMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OptionTradeMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, TradeIndicatorOpraCode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end OptionTradeMessage

/-- Option Trade Cancel Message: 48 bytes -/
structure OptionTradeCancelMessage where
  productId : BitVec 32
  tradeNumber : BitVec 32
  tradePrice : BitVec 64
  tradeVolume : BitVec 32
  tradeIndicatorOpraCode : TradeIndicatorOpraCode
  customerIndicator : BitVec 8
  filler2 : Alpha 2
  matchNumber : Alpha 8
  auctionId : BitVec 32
  filler12 : Alpha 12
  deriving DecidableEq, Repr

namespace OptionTradeCancelMessage

def encode (message : OptionTradeCancelMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 4 message.tradeNumber
    ++ (encodeUIntLE 8 message.tradePrice
    ++ (encodeUIntLE 4 message.tradeVolume
    ++ (TradeIndicatorOpraCode.encode message.tradeIndicatorOpraCode
    ++ (encodeUInt 1 message.customerIndicator
    ++ (Alpha.encode message.filler2
    ++ (Alpha.encode message.matchNumber
    ++ (encodeUIntLE 4 message.auctionId
    ++ (Alpha.encode message.filler12)))))))))

def decode (bytes : List UInt8) : Option (OptionTradeCancelMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (tradeNumber, bytes) ← decodeUIntLE 4 bytes
  let (tradePrice, bytes) ← decodeUIntLE 8 bytes
  let (tradeVolume, bytes) ← decodeUIntLE 4 bytes
  let (tradeIndicatorOpraCode, bytes) ← TradeIndicatorOpraCode.decode bytes
  let (customerIndicator, bytes) ← decodeUInt 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (matchNumber, bytes) ← Alpha.decode 8 bytes
  let (auctionId, bytes) ← decodeUIntLE 4 bytes
  let (filler12, bytes) ← Alpha.decode 12 bytes
  pure ({ productId, tradeNumber, tradePrice, tradeVolume, tradeIndicatorOpraCode, customerIndicator, filler2, matchNumber, auctionId, filler12 }, bytes)

@[simp] theorem encode_length (message : OptionTradeCancelMessage) : (encode message).length = 48 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, TradeIndicatorOpraCode.encode_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : OptionTradeCancelMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OptionTradeCancelMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, TradeIndicatorOpraCode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end OptionTradeCancelMessage

/-- Complex Order Trade Message: 48 bytes -/
structure ComplexOrderTradeMessage where
  productId : BitVec 32
  tradeNumber : BitVec 32
  tradePrice : BitVec 64
  tradeVolume : BitVec 32
  tradeIndicatorOpraCode : TradeIndicatorOpraCode
  customerIndicator : BitVec 8
  filler2 : Alpha 2
  matchNumber : Alpha 8
  auctionId : BitVec 32
  filler12 : Alpha 12
  deriving DecidableEq, Repr

namespace ComplexOrderTradeMessage

def encode (message : ComplexOrderTradeMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 4 message.tradeNumber
    ++ (encodeUIntLE 8 message.tradePrice
    ++ (encodeUIntLE 4 message.tradeVolume
    ++ (TradeIndicatorOpraCode.encode message.tradeIndicatorOpraCode
    ++ (encodeUInt 1 message.customerIndicator
    ++ (Alpha.encode message.filler2
    ++ (Alpha.encode message.matchNumber
    ++ (encodeUIntLE 4 message.auctionId
    ++ (Alpha.encode message.filler12)))))))))

def decode (bytes : List UInt8) : Option (ComplexOrderTradeMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (tradeNumber, bytes) ← decodeUIntLE 4 bytes
  let (tradePrice, bytes) ← decodeUIntLE 8 bytes
  let (tradeVolume, bytes) ← decodeUIntLE 4 bytes
  let (tradeIndicatorOpraCode, bytes) ← TradeIndicatorOpraCode.decode bytes
  let (customerIndicator, bytes) ← decodeUInt 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (matchNumber, bytes) ← Alpha.decode 8 bytes
  let (auctionId, bytes) ← decodeUIntLE 4 bytes
  let (filler12, bytes) ← Alpha.decode 12 bytes
  pure ({ productId, tradeNumber, tradePrice, tradeVolume, tradeIndicatorOpraCode, customerIndicator, filler2, matchNumber, auctionId, filler12 }, bytes)

@[simp] theorem encode_length (message : ComplexOrderTradeMessage) : (encode message).length = 48 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, TradeIndicatorOpraCode.encode_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : ComplexOrderTradeMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ComplexOrderTradeMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, TradeIndicatorOpraCode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end ComplexOrderTradeMessage

/-- Complex Order Trade Cancel Message: 48 bytes -/
structure ComplexOrderTradeCancelMessage where
  productId : BitVec 32
  tradeNumber : BitVec 32
  tradePrice : BitVec 64
  tradeVolume : BitVec 32
  tradeIndicatorOpraCode : TradeIndicatorOpraCode
  customerIndicator : BitVec 8
  filler2 : Alpha 2
  matchNumber : Alpha 8
  auctionId : BitVec 32
  filler12 : Alpha 12
  deriving DecidableEq, Repr

namespace ComplexOrderTradeCancelMessage

def encode (message : ComplexOrderTradeCancelMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 4 message.tradeNumber
    ++ (encodeUIntLE 8 message.tradePrice
    ++ (encodeUIntLE 4 message.tradeVolume
    ++ (TradeIndicatorOpraCode.encode message.tradeIndicatorOpraCode
    ++ (encodeUInt 1 message.customerIndicator
    ++ (Alpha.encode message.filler2
    ++ (Alpha.encode message.matchNumber
    ++ (encodeUIntLE 4 message.auctionId
    ++ (Alpha.encode message.filler12)))))))))

def decode (bytes : List UInt8) : Option (ComplexOrderTradeCancelMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (tradeNumber, bytes) ← decodeUIntLE 4 bytes
  let (tradePrice, bytes) ← decodeUIntLE 8 bytes
  let (tradeVolume, bytes) ← decodeUIntLE 4 bytes
  let (tradeIndicatorOpraCode, bytes) ← TradeIndicatorOpraCode.decode bytes
  let (customerIndicator, bytes) ← decodeUInt 1 bytes
  let (filler2, bytes) ← Alpha.decode 2 bytes
  let (matchNumber, bytes) ← Alpha.decode 8 bytes
  let (auctionId, bytes) ← decodeUIntLE 4 bytes
  let (filler12, bytes) ← Alpha.decode 12 bytes
  pure ({ productId, tradeNumber, tradePrice, tradeVolume, tradeIndicatorOpraCode, customerIndicator, filler2, matchNumber, auctionId, filler12 }, bytes)

@[simp] theorem encode_length (message : ComplexOrderTradeCancelMessage) : (encode message).length = 48 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, TradeIndicatorOpraCode.encode_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : ComplexOrderTradeCancelMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ComplexOrderTradeCancelMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, TradeIndicatorOpraCode.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end ComplexOrderTradeCancelMessage

/-- Option Auction Message: 48 bytes -/
structure OptionAuctionMessage where
  productId : BitVec 32
  auctionIdOrOrderId : BitVec 32
  type : BitVec 8
  auctionStatus : BitVec 8
  filler5 : Alpha 5
  side : BitVec 8
  priceLong : BitVec 64
  sizeLong : BitVec 32
  customerIndicator : BitVec 8
  filler9 : Alpha 9
  firmId : BitVec 16
  endTime : BitVec 64
  deriving DecidableEq, Repr

namespace OptionAuctionMessage

def encode (message : OptionAuctionMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 4 message.auctionIdOrOrderId
    ++ (encodeUInt 1 message.type
    ++ (encodeUInt 1 message.auctionStatus
    ++ (Alpha.encode message.filler5
    ++ (encodeUInt 1 message.side
    ++ (encodeUIntLE 8 message.priceLong
    ++ (encodeUIntLE 4 message.sizeLong
    ++ (encodeUInt 1 message.customerIndicator
    ++ (Alpha.encode message.filler9
    ++ (encodeUIntLE 2 message.firmId
    ++ (encodeUIntLE 8 message.endTime)))))))))))

def decode (bytes : List UInt8) : Option (OptionAuctionMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (auctionIdOrOrderId, bytes) ← decodeUIntLE 4 bytes
  let (type, bytes) ← decodeUInt 1 bytes
  let (auctionStatus, bytes) ← decodeUInt 1 bytes
  let (filler5, bytes) ← Alpha.decode 5 bytes
  let (side, bytes) ← decodeUInt 1 bytes
  let (priceLong, bytes) ← decodeUIntLE 8 bytes
  let (sizeLong, bytes) ← decodeUIntLE 4 bytes
  let (customerIndicator, bytes) ← decodeUInt 1 bytes
  let (filler9, bytes) ← Alpha.decode 9 bytes
  let (firmId, bytes) ← decodeUIntLE 2 bytes
  let (endTime, bytes) ← decodeUIntLE 8 bytes
  pure ({ productId, auctionIdOrOrderId, type, auctionStatus, filler5, side, priceLong, sizeLong, customerIndicator, filler9, firmId, endTime }, bytes)

@[simp] theorem encode_length (message : OptionAuctionMessage) : (encode message).length = 48 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : OptionAuctionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OptionAuctionMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end OptionAuctionMessage

/-- Option Exposition Message: 48 bytes -/
structure OptionExpositionMessage where
  productId : BitVec 32
  auctionIdOrOrderId : BitVec 32
  type : BitVec 8
  auctionStatus : BitVec 8
  filler5 : Alpha 5
  side : BitVec 8
  priceLong : BitVec 64
  sizeLong : BitVec 32
  customerIndicator : BitVec 8
  filler9 : Alpha 9
  firmId : BitVec 16
  endTime : BitVec 64
  deriving DecidableEq, Repr

namespace OptionExpositionMessage

def encode (message : OptionExpositionMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 4 message.auctionIdOrOrderId
    ++ (encodeUInt 1 message.type
    ++ (encodeUInt 1 message.auctionStatus
    ++ (Alpha.encode message.filler5
    ++ (encodeUInt 1 message.side
    ++ (encodeUIntLE 8 message.priceLong
    ++ (encodeUIntLE 4 message.sizeLong
    ++ (encodeUInt 1 message.customerIndicator
    ++ (Alpha.encode message.filler9
    ++ (encodeUIntLE 2 message.firmId
    ++ (encodeUIntLE 8 message.endTime)))))))))))

def decode (bytes : List UInt8) : Option (OptionExpositionMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (auctionIdOrOrderId, bytes) ← decodeUIntLE 4 bytes
  let (type, bytes) ← decodeUInt 1 bytes
  let (auctionStatus, bytes) ← decodeUInt 1 bytes
  let (filler5, bytes) ← Alpha.decode 5 bytes
  let (side, bytes) ← decodeUInt 1 bytes
  let (priceLong, bytes) ← decodeUIntLE 8 bytes
  let (sizeLong, bytes) ← decodeUIntLE 4 bytes
  let (customerIndicator, bytes) ← decodeUInt 1 bytes
  let (filler9, bytes) ← Alpha.decode 9 bytes
  let (firmId, bytes) ← decodeUIntLE 2 bytes
  let (endTime, bytes) ← decodeUIntLE 8 bytes
  pure ({ productId, auctionIdOrOrderId, type, auctionStatus, filler5, side, priceLong, sizeLong, customerIndicator, filler9, firmId, endTime }, bytes)

@[simp] theorem encode_length (message : OptionExpositionMessage) : (encode message).length = 48 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : OptionExpositionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : OptionExpositionMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end OptionExpositionMessage

/-- Complex Order Auction Message: 48 bytes -/
structure ComplexOrderAuctionMessage where
  productId : BitVec 32
  auctionIdOrOrderId : BitVec 32
  type : BitVec 8
  auctionStatus : BitVec 8
  filler5 : Alpha 5
  side : BitVec 8
  priceLong : BitVec 64
  sizeLong : BitVec 32
  customerIndicator : BitVec 8
  filler9 : Alpha 9
  firmId : BitVec 16
  endTime : BitVec 64
  deriving DecidableEq, Repr

namespace ComplexOrderAuctionMessage

def encode (message : ComplexOrderAuctionMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 4 message.auctionIdOrOrderId
    ++ (encodeUInt 1 message.type
    ++ (encodeUInt 1 message.auctionStatus
    ++ (Alpha.encode message.filler5
    ++ (encodeUInt 1 message.side
    ++ (encodeUIntLE 8 message.priceLong
    ++ (encodeUIntLE 4 message.sizeLong
    ++ (encodeUInt 1 message.customerIndicator
    ++ (Alpha.encode message.filler9
    ++ (encodeUIntLE 2 message.firmId
    ++ (encodeUIntLE 8 message.endTime)))))))))))

def decode (bytes : List UInt8) : Option (ComplexOrderAuctionMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (auctionIdOrOrderId, bytes) ← decodeUIntLE 4 bytes
  let (type, bytes) ← decodeUInt 1 bytes
  let (auctionStatus, bytes) ← decodeUInt 1 bytes
  let (filler5, bytes) ← Alpha.decode 5 bytes
  let (side, bytes) ← decodeUInt 1 bytes
  let (priceLong, bytes) ← decodeUIntLE 8 bytes
  let (sizeLong, bytes) ← decodeUIntLE 4 bytes
  let (customerIndicator, bytes) ← decodeUInt 1 bytes
  let (filler9, bytes) ← Alpha.decode 9 bytes
  let (firmId, bytes) ← decodeUIntLE 2 bytes
  let (endTime, bytes) ← decodeUIntLE 8 bytes
  pure ({ productId, auctionIdOrOrderId, type, auctionStatus, filler5, side, priceLong, sizeLong, customerIndicator, filler9, firmId, endTime }, bytes)

@[simp] theorem encode_length (message : ComplexOrderAuctionMessage) : (encode message).length = 48 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : ComplexOrderAuctionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ComplexOrderAuctionMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ComplexOrderAuctionMessage

/-- Complex Order Exposition Message: 48 bytes -/
structure ComplexOrderExpositionMessage where
  productId : BitVec 32
  auctionIdOrOrderId : BitVec 32
  type : BitVec 8
  auctionStatus : BitVec 8
  filler5 : Alpha 5
  side : BitVec 8
  priceLong : BitVec 64
  sizeLong : BitVec 32
  customerIndicator : BitVec 8
  filler9 : Alpha 9
  firmId : BitVec 16
  endTime : BitVec 64
  deriving DecidableEq, Repr

namespace ComplexOrderExpositionMessage

def encode (message : ComplexOrderExpositionMessage) : List UInt8 :=
  encodeUIntLE 4 message.productId
    ++ (encodeUIntLE 4 message.auctionIdOrOrderId
    ++ (encodeUInt 1 message.type
    ++ (encodeUInt 1 message.auctionStatus
    ++ (Alpha.encode message.filler5
    ++ (encodeUInt 1 message.side
    ++ (encodeUIntLE 8 message.priceLong
    ++ (encodeUIntLE 4 message.sizeLong
    ++ (encodeUInt 1 message.customerIndicator
    ++ (Alpha.encode message.filler9
    ++ (encodeUIntLE 2 message.firmId
    ++ (encodeUIntLE 8 message.endTime)))))))))))

def decode (bytes : List UInt8) : Option (ComplexOrderExpositionMessage × List UInt8) := do
  let (productId, bytes) ← decodeUIntLE 4 bytes
  let (auctionIdOrOrderId, bytes) ← decodeUIntLE 4 bytes
  let (type, bytes) ← decodeUInt 1 bytes
  let (auctionStatus, bytes) ← decodeUInt 1 bytes
  let (filler5, bytes) ← Alpha.decode 5 bytes
  let (side, bytes) ← decodeUInt 1 bytes
  let (priceLong, bytes) ← decodeUIntLE 8 bytes
  let (sizeLong, bytes) ← decodeUIntLE 4 bytes
  let (customerIndicator, bytes) ← decodeUInt 1 bytes
  let (filler9, bytes) ← Alpha.decode 9 bytes
  let (firmId, bytes) ← decodeUIntLE 2 bytes
  let (endTime, bytes) ← decodeUIntLE 8 bytes
  pure ({ productId, auctionIdOrOrderId, type, auctionStatus, filler5, side, priceLong, sizeLong, customerIndicator, filler9, firmId, endTime }, bytes)

@[simp] theorem encode_length (message : ComplexOrderExpositionMessage) : (encode message).length = 48 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length, encodeUInt_length, Alpha.encode_length]

theorem encode_length_pos (message : ComplexOrderExpositionMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : ComplexOrderExpositionMessage) (rest : List UInt8) :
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
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end ComplexOrderExpositionMessage

/-- Trading Status Message: 40 bytes -/
structure TradingStatusMessage where
  group : Alpha 2
  uniqueGroupId : BitVec 16
  underlyingSymbol : Alpha 10
  status : BitVec 8
  openingType : BitVec 8
  groupTradingEligibility : BitVec 8
  currentTradingSession : BitVec 8
  filler6 : Alpha 6
  scheduledOpeningTime : BitVec 64
  quotingWidth : BitVec 16
  quotingWidthType : BitVec 8
  filler5 : Alpha 5
  deriving DecidableEq, Repr

namespace TradingStatusMessage

def encode (message : TradingStatusMessage) : List UInt8 :=
  Alpha.encode message.group
    ++ (encodeUIntLE 2 message.uniqueGroupId
    ++ (Alpha.encode message.underlyingSymbol
    ++ (encodeUInt 1 message.status
    ++ (encodeUInt 1 message.openingType
    ++ (encodeUIntLE 1 message.groupTradingEligibility
    ++ (encodeUInt 1 message.currentTradingSession
    ++ (Alpha.encode message.filler6
    ++ (encodeUIntLE 8 message.scheduledOpeningTime
    ++ (encodeUIntLE 2 message.quotingWidth
    ++ (encodeUInt 1 message.quotingWidthType
    ++ (Alpha.encode message.filler5)))))))))))

def decode (bytes : List UInt8) : Option (TradingStatusMessage × List UInt8) := do
  let (group, bytes) ← Alpha.decode 2 bytes
  let (uniqueGroupId, bytes) ← decodeUIntLE 2 bytes
  let (underlyingSymbol, bytes) ← Alpha.decode 10 bytes
  let (status, bytes) ← decodeUInt 1 bytes
  let (openingType, bytes) ← decodeUInt 1 bytes
  let (groupTradingEligibility, bytes) ← decodeUIntLE 1 bytes
  let (currentTradingSession, bytes) ← decodeUInt 1 bytes
  let (filler6, bytes) ← Alpha.decode 6 bytes
  let (scheduledOpeningTime, bytes) ← decodeUIntLE 8 bytes
  let (quotingWidth, bytes) ← decodeUIntLE 2 bytes
  let (quotingWidthType, bytes) ← decodeUInt 1 bytes
  let (filler5, bytes) ← Alpha.decode 5 bytes
  pure ({ group, uniqueGroupId, underlyingSymbol, status, openingType, groupTradingEligibility, currentTradingSession, filler6, scheduledOpeningTime, quotingWidth, quotingWidthType, filler5 }, bytes)

@[simp] theorem encode_length (message : TradingStatusMessage) : (encode message).length = 40 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUIntLE_length, encodeUInt_length]

theorem encode_length_pos (message : TradingStatusMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TradingStatusMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end TradingStatusMessage

/-- Any Payload, selected by Message Type -/
inductive Payload where
  | loginMessage (message : LoginMessage) -- 1
  | loginAcknowledgementMessage (message : LoginAcknowledgementMessage) -- 2
  | logoutMessage (message : LogoutMessage) -- 3
  | logoutAcknowledgementMessage (message : LogoutAcknowledgementMessage) -- 4
  | retransmissionRequestMessage (message : RetransmissionRequestMessage) -- 5
  | retransmissionBeginMessage (message : RetransmissionBeginMessage) -- 6
  | retransmissionEndMessage (message : RetransmissionEndMessage) -- 7
  | retransmissionLineStatusMessage (message : RetransmissionLineStatusMessage) -- 8
  | heartbeatMessage (message : HeartbeatMessage) -- 9
  | endOfTransmissionMessage (message : EndOfTransmissionMessage) -- 11
  | errorMessage (message : ErrorMessage) -- 12
  | nonFlexOptionInstrumentMessage (message : NonFlexOptionInstrumentMessage) -- 20
  | flexOptionInstrumentMessage (message : FlexOptionInstrumentMessage) -- 21
  | complexNonFlexInstrumentMessage (message : ComplexNonFlexInstrumentMessage) -- 25
  | complexFlexInstrumentMessage (message : ComplexFlexInstrumentMessage) -- 26
  | optionOpeningPriceMessage (message : OptionOpeningPriceMessage) -- 58
  | optionMarketDepthLongMessage (message : OptionMarketDepthLongMessage) -- 30
  | complexMarketDepthLongMessage (message : ComplexMarketDepthLongMessage) -- 40
  | optionMarketDepthShortMessage (message : OptionMarketDepthShortMessage) -- 32
  | option2SidedQuoteLongMessage (message : Option2SidedQuoteLongMessage) -- 50
  | complex2SidedQuoteLongMessage (message : Complex2SidedQuoteLongMessage) -- 60
  | option2SidedQuoteShortMessage (message : Option2SidedQuoteShortMessage) -- 52
  | option1SidedQuoteLongMessage (message : Option1SidedQuoteLongMessage) -- 70
  | complex1SidedQuoteLongMessage (message : Complex1SidedQuoteLongMessage) -- 80
  | option1SidedQuoteShortMessage (message : Option1SidedQuoteShortMessage) -- 72
  | optionRequestForQuoteMessage (message : OptionRequestForQuoteMessage) -- 59
  | optionTradeMessage (message : OptionTradeMessage) -- 90
  | optionTradeCancelMessage (message : OptionTradeCancelMessage) -- 91
  | complexOrderTradeMessage (message : ComplexOrderTradeMessage) -- 95
  | complexOrderTradeCancelMessage (message : ComplexOrderTradeCancelMessage) -- 96
  | optionAuctionMessage (message : OptionAuctionMessage) -- 100
  | optionExpositionMessage (message : OptionExpositionMessage) -- 101
  | complexOrderAuctionMessage (message : ComplexOrderAuctionMessage) -- 105
  | complexOrderExpositionMessage (message : ComplexOrderExpositionMessage) -- 106
  | tradingStatusMessage (message : TradingStatusMessage) -- 110
  deriving DecidableEq, Repr

namespace Payload

/-- The Message Type each message is sent under -/
def tag : Payload → BitVec 8
  | .loginMessage _ => 1
  | .loginAcknowledgementMessage _ => 2
  | .logoutMessage _ => 3
  | .logoutAcknowledgementMessage _ => 4
  | .retransmissionRequestMessage _ => 5
  | .retransmissionBeginMessage _ => 6
  | .retransmissionEndMessage _ => 7
  | .retransmissionLineStatusMessage _ => 8
  | .heartbeatMessage _ => 9
  | .endOfTransmissionMessage _ => 11
  | .errorMessage _ => 12
  | .nonFlexOptionInstrumentMessage _ => 20
  | .flexOptionInstrumentMessage _ => 21
  | .complexNonFlexInstrumentMessage _ => 25
  | .complexFlexInstrumentMessage _ => 26
  | .optionOpeningPriceMessage _ => 58
  | .optionMarketDepthLongMessage _ => 30
  | .complexMarketDepthLongMessage _ => 40
  | .optionMarketDepthShortMessage _ => 32
  | .option2SidedQuoteLongMessage _ => 50
  | .complex2SidedQuoteLongMessage _ => 60
  | .option2SidedQuoteShortMessage _ => 52
  | .option1SidedQuoteLongMessage _ => 70
  | .complex1SidedQuoteLongMessage _ => 80
  | .option1SidedQuoteShortMessage _ => 72
  | .optionRequestForQuoteMessage _ => 59
  | .optionTradeMessage _ => 90
  | .optionTradeCancelMessage _ => 91
  | .complexOrderTradeMessage _ => 95
  | .complexOrderTradeCancelMessage _ => 96
  | .optionAuctionMessage _ => 100
  | .optionExpositionMessage _ => 101
  | .complexOrderAuctionMessage _ => 105
  | .complexOrderExpositionMessage _ => 106
  | .tradingStatusMessage _ => 110

def encode : Payload → List UInt8
  | .loginMessage message => LoginMessage.encode message
  | .loginAcknowledgementMessage message => LoginAcknowledgementMessage.encode message
  | .logoutMessage message => LogoutMessage.encode message
  | .logoutAcknowledgementMessage message => LogoutAcknowledgementMessage.encode message
  | .retransmissionRequestMessage message => RetransmissionRequestMessage.encode message
  | .retransmissionBeginMessage message => RetransmissionBeginMessage.encode message
  | .retransmissionEndMessage message => RetransmissionEndMessage.encode message
  | .retransmissionLineStatusMessage message => RetransmissionLineStatusMessage.encode message
  | .heartbeatMessage message => HeartbeatMessage.encode message
  | .endOfTransmissionMessage message => EndOfTransmissionMessage.encode message
  | .errorMessage message => ErrorMessage.encode message
  | .nonFlexOptionInstrumentMessage message => NonFlexOptionInstrumentMessage.encode message
  | .flexOptionInstrumentMessage message => FlexOptionInstrumentMessage.encode message
  | .complexNonFlexInstrumentMessage message => ComplexNonFlexInstrumentMessage.encode message
  | .complexFlexInstrumentMessage message => ComplexFlexInstrumentMessage.encode message
  | .optionOpeningPriceMessage message => OptionOpeningPriceMessage.encode message
  | .optionMarketDepthLongMessage message => OptionMarketDepthLongMessage.encode message
  | .complexMarketDepthLongMessage message => ComplexMarketDepthLongMessage.encode message
  | .optionMarketDepthShortMessage message => OptionMarketDepthShortMessage.encode message
  | .option2SidedQuoteLongMessage message => Option2SidedQuoteLongMessage.encode message
  | .complex2SidedQuoteLongMessage message => Complex2SidedQuoteLongMessage.encode message
  | .option2SidedQuoteShortMessage message => Option2SidedQuoteShortMessage.encode message
  | .option1SidedQuoteLongMessage message => Option1SidedQuoteLongMessage.encode message
  | .complex1SidedQuoteLongMessage message => Complex1SidedQuoteLongMessage.encode message
  | .option1SidedQuoteShortMessage message => Option1SidedQuoteShortMessage.encode message
  | .optionRequestForQuoteMessage message => OptionRequestForQuoteMessage.encode message
  | .optionTradeMessage message => OptionTradeMessage.encode message
  | .optionTradeCancelMessage message => OptionTradeCancelMessage.encode message
  | .complexOrderTradeMessage message => ComplexOrderTradeMessage.encode message
  | .complexOrderTradeCancelMessage message => ComplexOrderTradeCancelMessage.encode message
  | .optionAuctionMessage message => OptionAuctionMessage.encode message
  | .optionExpositionMessage message => OptionExpositionMessage.encode message
  | .complexOrderAuctionMessage message => ComplexOrderAuctionMessage.encode message
  | .complexOrderExpositionMessage message => ComplexOrderExpositionMessage.encode message
  | .tradingStatusMessage message => TradingStatusMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 10208 := by
  cases message with
  | loginMessage inner =>
    simp only [encode, LoginMessage.encode_length]
    omega
  | loginAcknowledgementMessage inner =>
    simp only [encode, LoginAcknowledgementMessage.encode_length]
    omega
  | logoutMessage inner =>
    simp only [encode, LogoutMessage.encode_length]
    omega
  | logoutAcknowledgementMessage inner =>
    simp only [encode, LogoutAcknowledgementMessage.encode_length]
    omega
  | retransmissionRequestMessage inner =>
    simp only [encode, RetransmissionRequestMessage.encode_length]
    omega
  | retransmissionBeginMessage inner =>
    simp only [encode, RetransmissionBeginMessage.encode_length]
    omega
  | retransmissionEndMessage inner =>
    simp only [encode, RetransmissionEndMessage.encode_length]
    omega
  | retransmissionLineStatusMessage inner =>
    have bound_inner := RetransmissionLineStatusMessage.encode_length_le inner
    simp only [encode]
    omega
  | heartbeatMessage inner =>
    simp only [encode, HeartbeatMessage.encode_length]
    omega
  | endOfTransmissionMessage inner =>
    simp only [encode, EndOfTransmissionMessage.encode_length]
    omega
  | errorMessage inner =>
    simp only [encode, ErrorMessage.encode_length]
    omega
  | nonFlexOptionInstrumentMessage inner =>
    simp only [encode, NonFlexOptionInstrumentMessage.encode_length]
    omega
  | flexOptionInstrumentMessage inner =>
    simp only [encode, FlexOptionInstrumentMessage.encode_length]
    omega
  | complexNonFlexInstrumentMessage inner =>
    have bound_inner := ComplexNonFlexInstrumentMessage.encode_length_le inner
    simp only [encode]
    omega
  | complexFlexInstrumentMessage inner =>
    have bound_inner := ComplexFlexInstrumentMessage.encode_length_le inner
    simp only [encode]
    omega
  | optionOpeningPriceMessage inner =>
    simp only [encode, OptionOpeningPriceMessage.encode_length]
    omega
  | optionMarketDepthLongMessage inner =>
    have bound_inner := OptionMarketDepthLongMessage.encode_length_le inner
    simp only [encode]
    omega
  | complexMarketDepthLongMessage inner =>
    have bound_inner := ComplexMarketDepthLongMessage.encode_length_le inner
    simp only [encode]
    omega
  | optionMarketDepthShortMessage inner =>
    have bound_inner := OptionMarketDepthShortMessage.encode_length_le inner
    simp only [encode]
    omega
  | option2SidedQuoteLongMessage inner =>
    simp only [encode, Option2SidedQuoteLongMessage.encode_length]
    omega
  | complex2SidedQuoteLongMessage inner =>
    simp only [encode, Complex2SidedQuoteLongMessage.encode_length]
    omega
  | option2SidedQuoteShortMessage inner =>
    simp only [encode, Option2SidedQuoteShortMessage.encode_length]
    omega
  | option1SidedQuoteLongMessage inner =>
    simp only [encode, Option1SidedQuoteLongMessage.encode_length]
    omega
  | complex1SidedQuoteLongMessage inner =>
    simp only [encode, Complex1SidedQuoteLongMessage.encode_length]
    omega
  | option1SidedQuoteShortMessage inner =>
    simp only [encode, Option1SidedQuoteShortMessage.encode_length]
    omega
  | optionRequestForQuoteMessage inner =>
    simp only [encode, OptionRequestForQuoteMessage.encode_length]
    omega
  | optionTradeMessage inner =>
    simp only [encode, OptionTradeMessage.encode_length]
    omega
  | optionTradeCancelMessage inner =>
    simp only [encode, OptionTradeCancelMessage.encode_length]
    omega
  | complexOrderTradeMessage inner =>
    simp only [encode, ComplexOrderTradeMessage.encode_length]
    omega
  | complexOrderTradeCancelMessage inner =>
    simp only [encode, ComplexOrderTradeCancelMessage.encode_length]
    omega
  | optionAuctionMessage inner =>
    simp only [encode, OptionAuctionMessage.encode_length]
    omega
  | optionExpositionMessage inner =>
    simp only [encode, OptionExpositionMessage.encode_length]
    omega
  | complexOrderAuctionMessage inner =>
    simp only [encode, ComplexOrderAuctionMessage.encode_length]
    omega
  | complexOrderExpositionMessage inner =>
    simp only [encode, ComplexOrderExpositionMessage.encode_length]
    omega
  | tradingStatusMessage inner =>
    simp only [encode, TradingStatusMessage.encode_length]
    omega

def decode (tag : BitVec 8) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 1 then (LoginMessage.decode bytes).map fun (message, rest) => (.loginMessage message, rest)
  else if tag = 2 then (LoginAcknowledgementMessage.decode bytes).map fun (message, rest) => (.loginAcknowledgementMessage message, rest)
  else if tag = 3 then (LogoutMessage.decode bytes).map fun (message, rest) => (.logoutMessage message, rest)
  else if tag = 4 then (LogoutAcknowledgementMessage.decode bytes).map fun (message, rest) => (.logoutAcknowledgementMessage message, rest)
  else if tag = 5 then (RetransmissionRequestMessage.decode bytes).map fun (message, rest) => (.retransmissionRequestMessage message, rest)
  else if tag = 6 then (RetransmissionBeginMessage.decode bytes).map fun (message, rest) => (.retransmissionBeginMessage message, rest)
  else if tag = 7 then (RetransmissionEndMessage.decode bytes).map fun (message, rest) => (.retransmissionEndMessage message, rest)
  else if tag = 8 then (RetransmissionLineStatusMessage.decode bytes).map fun (message, rest) => (.retransmissionLineStatusMessage message, rest)
  else if tag = 9 then (HeartbeatMessage.decode bytes).map fun (message, rest) => (.heartbeatMessage message, rest)
  else if tag = 11 then (EndOfTransmissionMessage.decode bytes).map fun (message, rest) => (.endOfTransmissionMessage message, rest)
  else if tag = 12 then (ErrorMessage.decode bytes).map fun (message, rest) => (.errorMessage message, rest)
  else if tag = 20 then (NonFlexOptionInstrumentMessage.decode bytes).map fun (message, rest) => (.nonFlexOptionInstrumentMessage message, rest)
  else if tag = 21 then (FlexOptionInstrumentMessage.decode bytes).map fun (message, rest) => (.flexOptionInstrumentMessage message, rest)
  else if tag = 25 then (ComplexNonFlexInstrumentMessage.decode bytes).map fun (message, rest) => (.complexNonFlexInstrumentMessage message, rest)
  else if tag = 26 then (ComplexFlexInstrumentMessage.decode bytes).map fun (message, rest) => (.complexFlexInstrumentMessage message, rest)
  else if tag = 58 then (OptionOpeningPriceMessage.decode bytes).map fun (message, rest) => (.optionOpeningPriceMessage message, rest)
  else if tag = 30 then (OptionMarketDepthLongMessage.decode bytes).map fun (message, rest) => (.optionMarketDepthLongMessage message, rest)
  else if tag = 40 then (ComplexMarketDepthLongMessage.decode bytes).map fun (message, rest) => (.complexMarketDepthLongMessage message, rest)
  else if tag = 32 then (OptionMarketDepthShortMessage.decode bytes).map fun (message, rest) => (.optionMarketDepthShortMessage message, rest)
  else if tag = 50 then (Option2SidedQuoteLongMessage.decode bytes).map fun (message, rest) => (.option2SidedQuoteLongMessage message, rest)
  else if tag = 60 then (Complex2SidedQuoteLongMessage.decode bytes).map fun (message, rest) => (.complex2SidedQuoteLongMessage message, rest)
  else if tag = 52 then (Option2SidedQuoteShortMessage.decode bytes).map fun (message, rest) => (.option2SidedQuoteShortMessage message, rest)
  else if tag = 70 then (Option1SidedQuoteLongMessage.decode bytes).map fun (message, rest) => (.option1SidedQuoteLongMessage message, rest)
  else if tag = 80 then (Complex1SidedQuoteLongMessage.decode bytes).map fun (message, rest) => (.complex1SidedQuoteLongMessage message, rest)
  else if tag = 72 then (Option1SidedQuoteShortMessage.decode bytes).map fun (message, rest) => (.option1SidedQuoteShortMessage message, rest)
  else if tag = 59 then (OptionRequestForQuoteMessage.decode bytes).map fun (message, rest) => (.optionRequestForQuoteMessage message, rest)
  else if tag = 90 then (OptionTradeMessage.decode bytes).map fun (message, rest) => (.optionTradeMessage message, rest)
  else if tag = 91 then (OptionTradeCancelMessage.decode bytes).map fun (message, rest) => (.optionTradeCancelMessage message, rest)
  else if tag = 95 then (ComplexOrderTradeMessage.decode bytes).map fun (message, rest) => (.complexOrderTradeMessage message, rest)
  else if tag = 96 then (ComplexOrderTradeCancelMessage.decode bytes).map fun (message, rest) => (.complexOrderTradeCancelMessage message, rest)
  else if tag = 100 then (OptionAuctionMessage.decode bytes).map fun (message, rest) => (.optionAuctionMessage message, rest)
  else if tag = 101 then (OptionExpositionMessage.decode bytes).map fun (message, rest) => (.optionExpositionMessage message, rest)
  else if tag = 105 then (ComplexOrderAuctionMessage.decode bytes).map fun (message, rest) => (.complexOrderAuctionMessage message, rest)
  else if tag = 106 then (ComplexOrderExpositionMessage.decode bytes).map fun (message, rest) => (.complexOrderExpositionMessage message, rest)
  else if tag = 110 then (TradingStatusMessage.decode bytes).map fun (message, rest) => (.tradingStatusMessage message, rest)
  else none

@[simp] theorem decode_encode (message : Payload) (rest : List UInt8) :
    decode (tag message) (encode message ++ rest) = some (message, rest) := by
  cases message <;> simp [decode, encode, tag]

end Payload

/-- Message -/
structure Message where
  messageHeaderFiller : Alpha 1
  timeOffsetFromReferenceTime : BitVec 32
  payload : Payload
  deriving DecidableEq, Repr

namespace Message

def encodeBody (message : Message) : List UInt8 :=
  encodeUInt 1 (Payload.tag message.payload)
    ++ (Alpha.encode message.messageHeaderFiller
    ++ (encodeUIntLE 4 message.timeOffsetFromReferenceTime
    ++ (Payload.encode message.payload)))

def decodeBody (bytes : List UInt8) : Option (Message × List UInt8) := do
  let (messageType, bytes) ← decodeUInt 1 bytes
  let (messageHeaderFiller, bytes) ← Alpha.decode 1 bytes
  let (timeOffsetFromReferenceTime, bytes) ← decodeUIntLE 4 bytes
  let (payload, bytes) ← Payload.decode messageType bytes
  pure ({ messageHeaderFiller, timeOffsetFromReferenceTime, payload }, bytes)

theorem decodeBody_encodeBody (message : Message) (rest : List UInt8) :
    decodeBody (encodeBody message ++ rest) = some (message, rest) := by
  unfold decodeBody encodeBody
  rw [List.append_assoc, decodeUInt_encodeUInt, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Payload.decode_encode, some_bind]
  rfl

/-- Every body fits the length prefix -/
theorem encodeBody_length_lt (message : Message) : (encodeBody message).length + 2 < 256 ^ 2 := by
  unfold encodeBody
  cases message.payload with
  | loginMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, LoginMessage.encode_length]
    omega
  | loginAcknowledgementMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, LoginAcknowledgementMessage.encode_length]
    omega
  | logoutMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, LogoutMessage.encode_length]
    omega
  | logoutAcknowledgementMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, LogoutAcknowledgementMessage.encode_length]
    omega
  | retransmissionRequestMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, RetransmissionRequestMessage.encode_length]
    omega
  | retransmissionBeginMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, RetransmissionBeginMessage.encode_length]
    omega
  | retransmissionEndMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, RetransmissionEndMessage.encode_length]
    omega
  | retransmissionLineStatusMessage inner =>
    have bound_inner := RetransmissionLineStatusMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length]
    omega
  | heartbeatMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, HeartbeatMessage.encode_length]
    omega
  | endOfTransmissionMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, EndOfTransmissionMessage.encode_length]
    omega
  | errorMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, ErrorMessage.encode_length]
    omega
  | nonFlexOptionInstrumentMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, NonFlexOptionInstrumentMessage.encode_length]
    omega
  | flexOptionInstrumentMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, FlexOptionInstrumentMessage.encode_length]
    omega
  | complexNonFlexInstrumentMessage inner =>
    have bound_inner := ComplexNonFlexInstrumentMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length]
    omega
  | complexFlexInstrumentMessage inner =>
    have bound_inner := ComplexFlexInstrumentMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length]
    omega
  | optionOpeningPriceMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, OptionOpeningPriceMessage.encode_length]
    omega
  | optionMarketDepthLongMessage inner =>
    have bound_inner := OptionMarketDepthLongMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length]
    omega
  | complexMarketDepthLongMessage inner =>
    have bound_inner := ComplexMarketDepthLongMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length]
    omega
  | optionMarketDepthShortMessage inner =>
    have bound_inner := OptionMarketDepthShortMessage.encode_length_le inner
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length]
    omega
  | option2SidedQuoteLongMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, Option2SidedQuoteLongMessage.encode_length]
    omega
  | complex2SidedQuoteLongMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, Complex2SidedQuoteLongMessage.encode_length]
    omega
  | option2SidedQuoteShortMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, Option2SidedQuoteShortMessage.encode_length]
    omega
  | option1SidedQuoteLongMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, Option1SidedQuoteLongMessage.encode_length]
    omega
  | complex1SidedQuoteLongMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, Complex1SidedQuoteLongMessage.encode_length]
    omega
  | option1SidedQuoteShortMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, Option1SidedQuoteShortMessage.encode_length]
    omega
  | optionRequestForQuoteMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, OptionRequestForQuoteMessage.encode_length]
    omega
  | optionTradeMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, OptionTradeMessage.encode_length]
    omega
  | optionTradeCancelMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, OptionTradeCancelMessage.encode_length]
    omega
  | complexOrderTradeMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, ComplexOrderTradeMessage.encode_length]
    omega
  | complexOrderTradeCancelMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, ComplexOrderTradeCancelMessage.encode_length]
    omega
  | optionAuctionMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, OptionAuctionMessage.encode_length]
    omega
  | optionExpositionMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, OptionExpositionMessage.encode_length]
    omega
  | complexOrderAuctionMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, ComplexOrderAuctionMessage.encode_length]
    omega
  | complexOrderExpositionMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, ComplexOrderExpositionMessage.encode_length]
    omega
  | tradingStatusMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUInt_length, Alpha.encode_length, encodeUIntLE_length, TradingStatusMessage.encode_length]
    omega

/-- Size rule: Message Length counts the bytes after it plus 2, so it is written from the body and checked on decode -/
def encode : Message → List UInt8 :=
  encodeFramedLE 2 2 encodeBody

def decode : List UInt8 → Option (Message × List UInt8) :=
  decodeFramedLE 2 2 decodeBody

@[simp] theorem decode_encode (message : Message) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) :=
  decodeFramedLE_encodeFramedLE 2 2 encodeBody decodeBody message (decodeBody_encodeBody message) (encodeBody_length_lt message) rest

theorem encode_length_pos (message : Message) : (encode message).length > 0 := by
  unfold encode
  rw [encodeFramedLE_length]
  omega

end Message

/-- Block: the body, which the record carries with the proof it fits its frame -/
structure BlockBody where
  numberOfMessagesInBlock : BitVec 16
  blockContentBitField : BitVec 32
  lineName : LineName
  blockHeaderFiller : Alpha 7
  referenceTimestamp : BitVec 64
  messageSequenceNumber : BitVec 64
  message : List Message
  deriving DecidableEq, Repr

namespace BlockBody

def encodeBody (message : BlockBody) : List UInt8 :=
  encodeUIntLE 2 message.numberOfMessagesInBlock
    ++ (encodeUIntLE 4 message.blockContentBitField
    ++ (LineName.encode message.lineName
    ++ (Alpha.encode message.blockHeaderFiller
    ++ (encodeUIntLE 8 message.referenceTimestamp
    ++ (encodeUIntLE 8 message.messageSequenceNumber
    ++ (encodeMany Message.encode message.message))))))

def decodeBody (bytes : List UInt8) : Option BlockBody := do
  let (numberOfMessagesInBlock, bytes) ← decodeUIntLE 2 bytes
  let (blockContentBitField, bytes) ← decodeUIntLE 4 bytes
  let (lineName, bytes) ← LineName.decode bytes
  let (blockHeaderFiller, bytes) ← Alpha.decode 7 bytes
  let (referenceTimestamp, bytes) ← decodeUIntLE 8 bytes
  let (messageSequenceNumber, bytes) ← decodeUIntLE 8 bytes
  let message ← decodeAll Message.decode bytes.length bytes
  pure { numberOfMessagesInBlock, blockContentBitField, lineName, blockHeaderFiller, referenceTimestamp, messageSequenceNumber, message }

theorem decodeBody_encodeBody (message : BlockBody) : decodeBody (encodeBody message) = some message := by
  unfold decodeBody encodeBody
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [LineName.decode_encode, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeAll_encodeMany Message.encode Message.decode Message.decode_encode Message.encode_length_pos message.message _ (encodeMany_length_ge Message.encode Message.encode_length_pos message.message), some_bind]
  rfl

end BlockBody

/-- Block: the body with the proof its encoding fits Block Size, whose 2 bytes no bound of the fields fits -/
abbrev Block := Fitting BlockBody.encodeBody 2 65536

namespace Block

def encode (message : Block) : List UInt8 :=
  encodeFramedLE 2 2 BlockBody.encodeBody message.val

def decode : List UInt8 → Option (Block × List UInt8) :=
  decodeFittingAllLE 2 2 BlockBody.encodeBody BlockBody.decodeBody

@[simp] theorem decode_encode (message : Block) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) :=
  decodeFittingAllLE_encodeFramedLE 2 2 BlockBody.encodeBody BlockBody.decodeBody message (BlockBody.decodeBody_encodeBody message.val) rest

theorem encode_length_pos (message : Block) : (encode message).length > 0 := by
  unfold encode
  rw [encodeFramedLE_length]
  omega

/-- The most bytes an encoding can take: what the prefix can count, by the fit the message carries -/
theorem encode_length_le (message : Block) : (encode message).length ≤ 65535 := by
  have fits := message.fits
  unfold encode
  rw [encodeFramedLE_length]
  omega

end Block

/-- Packet -/
structure Packet where
  block : List Block
  deriving DecidableEq, Repr

namespace Packet

def encode (message : Packet) : List UInt8 :=
  encodeMany Block.encode message.block

def decode (bytes : List UInt8) : Option Packet := do
  let block ← decodeAll Block.decode bytes.length bytes
  pure { block }

theorem decode_encode (message : Packet) : decode (encode message) = some message := by
  unfold decode encode
  rw [decodeAll_encodeMany Block.encode Block.decode Block.decode_encode Block.encode_length_pos message.block _ (encodeMany_length_ge Block.encode Block.encode_length_pos message.block), some_bind]
  rfl

end Packet

end Omi.BoxBoxoptionsBinaryretransmissionBoxbinaryV10
