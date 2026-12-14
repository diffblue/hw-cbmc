-- IEEE 1076-2008 15.5.3: a based literal with an exponent; the
-- exponent is decimal and scales by a power of the base
entity based_exponent1 is
  port(y : out integer range 0 to 15);
end;
architecture rtl of based_exponent1 is
  constant c : integer := 2#1#E3;
  constant d : integer := 16#A#E0;
  constant e : integer := 16#A#E1;
  constant f : integer := 10#1#e+1;
  constant g : integer := 2#1_0#E2;
begin
  y <= c;
  p1: assert c = 8 and d = 10;
  p2: assert e = 160 and f = 10 and g = 8;
  p3: assert y = 8;
end;
