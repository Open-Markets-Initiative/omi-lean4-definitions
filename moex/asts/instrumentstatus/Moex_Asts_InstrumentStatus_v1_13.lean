import Wire

/-!
# Moscow Exchange SIMBA ASTS Instrument Status v1.13

Generated from the binary model, with the proofs the model's rules call for: every record
decodes back to what was encoded; a message dispatch selects the message its type names;
a count is written from the list it counts; a length prefix is written from the bytes it frames;
and a packet read to the end of its data decodes to the messages that were written.

Text fields are kept byte for byte, padding included, so what is decoded encodes back unchanged.
Prices with implied decimals are proven as the integers on the wire.

Note: Msg Flags is a bit field set, proven as its 2 byte integer rather than bit by bit

License: MIT No Attribution
-/

namespace Omi.MoexAstsInstrumentstatusSimbaV113

/-- Trading Session Id: one byte code -/
def TradingSessionId.codes : List UInt8 :=
  [0x4E, 0x4F, 0x43, 0x46, 0x42, 0x54, 0x53, 0x4C, 0x44, 0x49, 0x45, 0x41, 0x61, 0x62, 0x70]

inductive TradingSessionId where
  | unavailable -- Unavailable
  | opening -- Opening
  | closed -- Closed
  | closing -- Closing
  | break_ -- Break
  | trading -- Trading
  | aOpening -- A Opening
  | aClosing -- A Closing
  | aLargePackages -- A Large Packages
  | aDiscrete -- A Discrete
  | aClosingPrice -- A Closing Price
  | aBidCollection -- A Bid Collection
  | aTrades -- A Trades
  | aBidsBlocked -- A Bids Blocked
  | aBidsExcecute -- A Bids Excecute
  | unlisted (byte : { byte : UInt8 // byte ∉ TradingSessionId.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TradingSessionId

def toByte : TradingSessionId → UInt8
  | .unavailable => 0x4E
  | .opening => 0x4F
  | .closed => 0x43
  | .closing => 0x46
  | .break_ => 0x42
  | .trading => 0x54
  | .aOpening => 0x53
  | .aClosing => 0x4C
  | .aLargePackages => 0x44
  | .aDiscrete => 0x49
  | .aClosingPrice => 0x45
  | .aBidCollection => 0x41
  | .aTrades => 0x61
  | .aBidsBlocked => 0x62
  | .aBidsExcecute => 0x70
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TradingSessionId :=
  if byte = 0x4E then .unavailable
  else if byte = 0x4F then .opening
  else if byte = 0x43 then .closed
  else if byte = 0x46 then .closing
  else if byte = 0x42 then .break_
  else if byte = 0x54 then .trading
  else if byte = 0x53 then .aOpening
  else if byte = 0x4C then .aClosing
  else if byte = 0x44 then .aLargePackages
  else if byte = 0x49 then .aDiscrete
  else if byte = 0x45 then .aClosingPrice
  else if byte = 0x41 then .aBidCollection
  else if byte = 0x61 then .aTrades
  else if byte = 0x62 then .aBidsBlocked
  else .aBidsExcecute

def ofByte (byte : UInt8) : TradingSessionId :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TradingSessionId) : ofByte value.toByte = value := by
  cases value with
  | unavailable => decide
  | opening => decide
  | closed => decide
  | closing => decide
  | break_ => decide
  | trading => decide
  | aOpening => decide
  | aClosing => decide
  | aLargePackages => decide
  | aDiscrete => decide
  | aClosingPrice => decide
  | aBidCollection => decide
  | aTrades => decide
  | aBidsBlocked => decide
  | aBidsExcecute => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TradingSessionId) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TradingSessionId × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TradingSessionId) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TradingSessionId) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TradingSessionId) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TradingSessionId

/-- Trading Session Sub Id: one byte code -/
def TradingSessionSubId.codes : List UInt8 :=
  [0x4E, 0x4F, 0x43, 0x46, 0x42, 0x54, 0x53, 0x4C, 0x44, 0x49, 0x45, 0x41, 0x61, 0x62, 0x70]

inductive TradingSessionSubId where
  | unavailable -- Unavailable
  | opening -- Opening
  | closed -- Closed
  | closing -- Closing
  | break_ -- Break
  | trading -- Trading
  | aOpening -- A Opening
  | aClosing -- A Closing
  | aLargePackages -- A Large Packages
  | aDiscrete -- A Discrete
  | aClosingPrice -- A Closing Price
  | aBidCollection -- A Bid Collection
  | aTrades -- A Trades
  | aBidsBlocked -- A Bids Blocked
  | aBidsExcecute -- A Bids Excecute
  | unlisted (byte : { byte : UInt8 // byte ∉ TradingSessionSubId.codes }) -- any other code, kept as it is
  deriving DecidableEq, Repr

namespace TradingSessionSubId

def toByte : TradingSessionSubId → UInt8
  | .unavailable => 0x4E
  | .opening => 0x4F
  | .closed => 0x43
  | .closing => 0x46
  | .break_ => 0x42
  | .trading => 0x54
  | .aOpening => 0x53
  | .aClosing => 0x4C
  | .aLargePackages => 0x44
  | .aDiscrete => 0x49
  | .aClosingPrice => 0x45
  | .aBidCollection => 0x41
  | .aTrades => 0x61
  | .aBidsBlocked => 0x62
  | .aBidsExcecute => 0x70
  | .unlisted byte => byte.val

/-- The constructor of a listed code -/
def listed (byte : UInt8) : TradingSessionSubId :=
  if byte = 0x4E then .unavailable
  else if byte = 0x4F then .opening
  else if byte = 0x43 then .closed
  else if byte = 0x46 then .closing
  else if byte = 0x42 then .break_
  else if byte = 0x54 then .trading
  else if byte = 0x53 then .aOpening
  else if byte = 0x4C then .aClosing
  else if byte = 0x44 then .aLargePackages
  else if byte = 0x49 then .aDiscrete
  else if byte = 0x45 then .aClosingPrice
  else if byte = 0x41 then .aBidCollection
  else if byte = 0x61 then .aTrades
  else if byte = 0x62 then .aBidsBlocked
  else .aBidsExcecute

def ofByte (byte : UInt8) : TradingSessionSubId :=
  if known : byte ∈ codes then listed byte else .unlisted ⟨byte, known⟩

theorem ofByte_toByte (value : TradingSessionSubId) : ofByte value.toByte = value := by
  cases value with
  | unavailable => decide
  | opening => decide
  | closed => decide
  | closing => decide
  | break_ => decide
  | trading => decide
  | aOpening => decide
  | aClosing => decide
  | aLargePackages => decide
  | aDiscrete => decide
  | aClosingPrice => decide
  | aBidCollection => decide
  | aTrades => decide
  | aBidsBlocked => decide
  | aBidsExcecute => decide
  | unlisted byte => simp [ofByte, toByte, byte.property]

def encode (value : TradingSessionSubId) : List UInt8 :=
  [value.toByte]

def decode : List UInt8 → Option (TradingSessionSubId × List UInt8)
  | byte :: rest => some (ofByte byte, rest)
  | [] => none

@[simp] theorem encode_length (value : TradingSessionSubId) : (encode value).length = 1 :=
  rfl

theorem encode_length_pos (value : TradingSessionSubId) : (encode value).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (value : TradingSessionSubId) (rest : List UInt8) :
    decode (encode value ++ rest) = some (value, rest) := by
  simp [decode, encode, ofByte_toByte]

end TradingSessionSubId

/-- Market Data Packet Header: 16 bytes -/
structure MarketDataPacketHeader where
  msgSeqNum : BitVec 32
  msgSize : BitVec 16
  msgFlags : BitVec 16
  sendingTime : BitVec 64
  deriving DecidableEq, Repr

namespace MarketDataPacketHeader

def encode (message : MarketDataPacketHeader) : List UInt8 :=
  encodeUIntLE 4 message.msgSeqNum
    ++ (encodeUIntLE 2 message.msgSize
    ++ (encodeUIntLE 2 message.msgFlags
    ++ (encodeUIntLE 8 message.sendingTime)))

def decode (bytes : List UInt8) : Option (MarketDataPacketHeader × List UInt8) := do
  let (msgSeqNum, bytes) ← decodeUIntLE 4 bytes
  let (msgSize, bytes) ← decodeUIntLE 2 bytes
  let (msgFlags, bytes) ← decodeUIntLE 2 bytes
  let (sendingTime, bytes) ← decodeUIntLE 8 bytes
  pure ({ msgSeqNum, msgSize, msgFlags, sendingTime }, bytes)

@[simp] theorem encode_length (message : MarketDataPacketHeader) : (encode message).length = 16 := by
  unfold encode
  simp only [List.length_append, encodeUIntLE_length]

theorem encode_length_pos (message : MarketDataPacketHeader) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : MarketDataPacketHeader) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [decodeUIntLE_encodeUIntLE, some_bind]
  rfl

end MarketDataPacketHeader

/-- Heartbeat Message: 0 bytes -/
structure HeartbeatMessage where
  deriving DecidableEq, Repr

namespace HeartbeatMessage

def encode (_ : HeartbeatMessage) : List UInt8 :=
  []

def decode (bytes : List UInt8) : Option (HeartbeatMessage × List UInt8) :=
  some (⟨⟩, bytes)

@[simp] theorem encode_length (message : HeartbeatMessage) : (encode message).length = 0 := by
  simp [encode]

@[simp] theorem decode_encode (message : HeartbeatMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  simp [decode, encode]

end HeartbeatMessage

/-- Security Status Message: 35 bytes -/
structure SecurityStatusMessage where
  tradingSessionId : TradingSessionId
  tradingSessionSubId : TradingSessionSubId
  board : Alpha 4
  symbol : Alpha 12
  lowLimitPx : BitVec 64
  highLimitPx : BitVec 64
  secStatus : Alpha 1
  deriving DecidableEq, Repr

namespace SecurityStatusMessage

def encode (message : SecurityStatusMessage) : List UInt8 :=
  TradingSessionId.encode message.tradingSessionId
    ++ (TradingSessionSubId.encode message.tradingSessionSubId
    ++ (Alpha.encode message.board
    ++ (Alpha.encode message.symbol
    ++ (encodeUIntLE 8 message.lowLimitPx
    ++ (encodeUIntLE 8 message.highLimitPx
    ++ (Alpha.encode message.secStatus))))))

def decode (bytes : List UInt8) : Option (SecurityStatusMessage × List UInt8) := do
  let (tradingSessionId, bytes) ← TradingSessionId.decode bytes
  let (tradingSessionSubId, bytes) ← TradingSessionSubId.decode bytes
  let (board, bytes) ← Alpha.decode 4 bytes
  let (symbol, bytes) ← Alpha.decode 12 bytes
  let (lowLimitPx, bytes) ← decodeUIntLE 8 bytes
  let (highLimitPx, bytes) ← decodeUIntLE 8 bytes
  let (secStatus, bytes) ← Alpha.decode 1 bytes
  pure ({ tradingSessionId, tradingSessionSubId, board, symbol, lowLimitPx, highLimitPx, secStatus }, bytes)

@[simp] theorem encode_length (message : SecurityStatusMessage) : (encode message).length = 35 := by
  unfold encode
  simp only [List.length_append, TradingSessionId.encode_length, TradingSessionSubId.encode_length, Alpha.encode_length, encodeUIntLE_length]

theorem encode_length_pos (message : SecurityStatusMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : SecurityStatusMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, TradingSessionId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, TradingSessionSubId.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [List.append_assoc, decodeUIntLE_encodeUIntLE, some_bind]
  dsimp only
  rw [Alpha.decode_encode, some_bind]
  rfl

end SecurityStatusMessage

/-- Trading Session Status Message: 2 bytes -/
structure TradingSessionStatusMessage where
  marketSegmentId : Alpha 1
  tradSesStatus : BitVec 8
  deriving DecidableEq, Repr

namespace TradingSessionStatusMessage

def encode (message : TradingSessionStatusMessage) : List UInt8 :=
  Alpha.encode message.marketSegmentId
    ++ (encodeUInt 1 message.tradSesStatus)

def decode (bytes : List UInt8) : Option (TradingSessionStatusMessage × List UInt8) := do
  let (marketSegmentId, bytes) ← Alpha.decode 1 bytes
  let (tradSesStatus, bytes) ← decodeUInt 1 bytes
  pure ({ marketSegmentId, tradSesStatus }, bytes)

@[simp] theorem encode_length (message : TradingSessionStatusMessage) : (encode message).length = 2 := by
  unfold encode
  simp only [List.length_append, Alpha.encode_length, encodeUInt_length]

theorem encode_length_pos (message : TradingSessionStatusMessage) : (encode message).length > 0 := by
  rw [encode_length]
  decide

@[simp] theorem decode_encode (message : TradingSessionStatusMessage) (rest : List UInt8) :
    decode (encode message ++ rest) = some (message, rest) := by
  unfold decode encode
  rw [List.append_assoc, Alpha.decode_encode, some_bind]
  dsimp only
  rw [decodeUInt_encodeUInt, some_bind]
  rfl

end TradingSessionStatusMessage

/-- Any Payload, selected by Template Id -/
inductive Payload where
  | heartbeatMessage (message : HeartbeatMessage) -- 1
  | securityStatusMessage (message : SecurityStatusMessage) -- 9
  | tradingSessionStatusMessage (message : TradingSessionStatusMessage) -- 11
  deriving DecidableEq, Repr

namespace Payload

/-- The Template Id each message is sent under -/
def tag : Payload → BitVec 16
  | .heartbeatMessage _ => 1
  | .securityStatusMessage _ => 9
  | .tradingSessionStatusMessage _ => 11

def encode : Payload → List UInt8
  | .heartbeatMessage message => HeartbeatMessage.encode message
  | .securityStatusMessage message => SecurityStatusMessage.encode message
  | .tradingSessionStatusMessage message => TradingSessionStatusMessage.encode message

/-- The most bytes any message's encoding can take -/
theorem encode_length_le (message : Payload) : (encode message).length ≤ 35 := by
  cases message with
  | heartbeatMessage inner =>
    simp only [encode, HeartbeatMessage.encode_length]
    omega
  | securityStatusMessage inner =>
    simp only [encode, SecurityStatusMessage.encode_length]
    omega
  | tradingSessionStatusMessage inner =>
    simp only [encode, TradingSessionStatusMessage.encode_length]
    omega

def decode (tag : BitVec 16) (bytes : List UInt8) : Option (Payload × List UInt8) :=
  if tag = 1 then (HeartbeatMessage.decode bytes).map fun (message, rest) => (.heartbeatMessage message, rest)
  else if tag = 9 then (SecurityStatusMessage.decode bytes).map fun (message, rest) => (.securityStatusMessage message, rest)
  else if tag = 11 then (TradingSessionStatusMessage.decode bytes).map fun (message, rest) => (.tradingSessionStatusMessage message, rest)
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
theorem encode_length_le (message : Message) : (encode message).length ≤ 43 := by
  unfold encode
  cases message.payload with
  | heartbeatMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, HeartbeatMessage.encode_length]
    omega
  | securityStatusMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, SecurityStatusMessage.encode_length]
    omega
  | tradingSessionStatusMessage inner =>
    simp only [Payload.encode, List.length_append, ← Nat.add_assoc, encodeUIntLE_length, TradingSessionStatusMessage.encode_length]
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

/-- Udp Packet -/
structure UdpPacket where
  marketDataPacketHeader : MarketDataPacketHeader
  message : List Message
  deriving DecidableEq, Repr

namespace UdpPacket

def encode (message : UdpPacket) : List UInt8 :=
  MarketDataPacketHeader.encode message.marketDataPacketHeader
    ++ (encodeMany Message.encode message.message)

def decode (bytes : List UInt8) : Option UdpPacket := do
  let (marketDataPacketHeader, bytes) ← MarketDataPacketHeader.decode bytes
  let message ← decodeAll Message.decode bytes.length bytes
  pure { marketDataPacketHeader, message }

theorem encode_length_pos (message : UdpPacket) : (encode message).length > 0 := by
  unfold encode
  simp only [MarketDataPacketHeader.encode_length, List.length_append]
  omega

theorem decode_encode (message : UdpPacket) : decode (encode message) = some message := by
  unfold decode encode
  rw [MarketDataPacketHeader.decode_encode, some_bind]
  dsimp only
  rw [decodeAll_encodeMany Message.encode Message.decode Message.decode_encode Message.encode_length_pos message.message _ (encodeMany_length_ge Message.encode Message.encode_length_pos message.message), some_bind]
  rfl

end UdpPacket

end Omi.MoexAstsInstrumentstatusSimbaV113
