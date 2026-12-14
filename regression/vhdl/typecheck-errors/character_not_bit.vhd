-- IEEE 1076-2008 5.2.2.1, 16.3: NUL is a literal of character only,
-- not of bit
entity character_not_bit is
  port(y : out bit);
end;
architecture rtl of character_not_bit is
begin
  y <= NUL;
end;
