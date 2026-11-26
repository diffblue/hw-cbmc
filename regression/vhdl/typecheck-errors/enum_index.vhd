-- IEEE 1076-2008 5.3.2.1 permits any discrete type as the index
-- subtype; only integer index subtypes are supported
entity enum_index is
end;
architecture rtl of enum_index is
  type state_t is (idle, run, done);
  type t is array (state_t range <>) of bit;
  constant c : t := "101";
begin
end;
