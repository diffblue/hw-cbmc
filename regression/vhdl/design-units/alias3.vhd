-- IEEE 1076-2008 6.6.2: an object alias with a subtype indication whose
-- index range differs from that of the aliased object; the alias
-- denotes the object as in a type conversion (9.3.6), element by
-- element from the left: high(3) is v(7), and rev(0) is v(3)
entity alias3 is
  port(v : in bit_vector(7 downto 0); y : out bit_vector(0 to 3));
end;
architecture rtl of alias3 is
  alias high : bit_vector(3 downto 0) is v(7 downto 4);
  alias rev : bit_vector(0 to 3) is v(3 downto 0);
  -- an alias of an alias
  alias high2 : bit_vector(1 to 4) is high;
begin
  y <= rev;
  p1: assert high(3) = v(7) and high(0) = v(4);
  p2: assert rev(0) = v(3) and rev(3) = v(0);
  p3: assert high'left = 3 and high'right = 0 and rev'left = 0;
  p4: assert high(3 downto 2) = v(7 downto 6);
  p5: assert high2(1) = v(7) and high2'low = 1;
  p6: assert y(1) = v(2);
end;
