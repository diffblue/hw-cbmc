-- IEEE 1076-2008 15.5.2: the exponent of an integer literal must not
-- be negative
entity based_exponent_negative is
  port(y : out integer);
end;
architecture rtl of based_exponent_negative is
begin
  y <= 16#A0#E-1;
end;
