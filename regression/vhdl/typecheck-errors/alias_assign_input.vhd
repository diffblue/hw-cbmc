-- IEEE 1076-2008 6.6.2: an alias denotes the object; an in port cannot
-- be assigned through an alias of it
entity alias_assign_input is
  port(v : in bit_vector(7 downto 0); y : out bit);
end;
architecture rtl of alias_assign_input is
  alias high : bit_vector(3 downto 0) is v(7 downto 4);
begin
  high(3) <= '1';
  y <= v(0);
end;
