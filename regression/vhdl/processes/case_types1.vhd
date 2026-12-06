-- IEEE 1076-2008 10.9: the expression of a case statement is of a
-- discrete type or of a one-dimensional character array type, and each
-- choice is of the type of the expression; a range choice may be a
-- range of an enumeration type.
library ieee;
use ieee.std_logic_1164.all;
entity case_types1 is
  port(a : in bit_vector(1 downto 0); s : in std_logic_vector(1 downto 0);
       i : in integer range 0 to 100;
       y1, y2, y3, y4, y5 : out bit);
end;
architecture rtl of case_types1 is
  type colour is (red, green, blue, black);
  type small is range 0 to 100;
  signal c : colour := red;
  signal n : small;
begin
  n <= small(i);

  -- IEEE 1076-2008 10.5.4: a selected signal assignment follows the
  -- rules of the case statement
  with a select y1 <= '1' when "01" | "10", '0' when others;

  process(a, s, c, n)
  begin
    case a is -- bit_vector is a character array type
      when "00" | "11" => y2 <= '0';
      when "01" | "10" => y2 <= '1';
    end case;
    case s is -- std_logic_vector is a character array type
      when "01" | "10" => y3 <= '1';
      when others => y3 <= '0';
    end case;
    case c is -- an enumeration type, with a range choice
      when red to green => y4 <= '1';
      when blue | black => y4 <= '0';
    end case;
    case n is -- the choices small'low and small'high are of type small
      when small'low to 50 => y5 <= '1';
      when 51 to small'high => y5 <= '0';
    end case;
  end process;

  p1: assert (y1 = '1') = (a(1) /= a(0));
  p2: assert y2 = y1;
  p3: assert (y3 = '1') = (s = "01" or s = "10");
  p4: assert (y4 = '1') = (c = red or c = green);
  p5: assert (y5 = '1') = (i <= 50);
end;
