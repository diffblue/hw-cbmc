-- IEEE 1076-2008 9.2.5, 9.3.2, 15.8: a concatenation of string,
-- character and bit string literals takes its type from the context:
-- string, bit_vector or std_logic_vector; without a context, e.g., as
-- both operands of a relational operator, it is a std_logic_vector
library ieee;
use ieee.std_logic_1164.all;
entity literal_concatenation1 is
  port(w : out std_logic_vector(1 downto 0);
       v : out bit_vector(2 downto 0));
end;
architecture rtl of literal_concatenation1 is
  constant s : string := "01" & x"F";
  constant b : bit_vector := "01" & '1';
  constant b2 : bit_vector := '1' & '0';
  constant slv : std_logic_vector := "01" & x"F";
  constant slv2 : std_logic_vector(0 to 2) := '0' & "10";
begin
  w <= '1' & '0';
  v <= "1" & "10";
  p1: assert s'length = 6 and s(1) = '0' and s(6) = '1';
  p2: assert b'length = 3 and b(0) = '0' and b(2) = '1';
  p3: assert b2 = "10" and b2'left = 0;
  p4: assert slv'length = 6 and slv(2) = '1';
  p5: assert slv2 = "010";
  p6: assert w = "10" and v = "110";
  p7: assert "01" & "1" = "011";
end;
