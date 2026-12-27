-- IEEE 1076-2008 15.5.3: a based literal with an exponent
entity based_exponent1 is
  port(y : out integer range 0 to 15);
end;
architecture rtl of based_exponent1 is
  constant c : integer := 2#1#E3;
  constant d : integer := 16#A#E0;
begin
  y <= c;
  p1: assert c = 8 and d = 10;
  p2: assert y = 8;
end;
