-- IEEE 1076-2008 10.10: the discrete range of a for loop may be a
-- discrete subtype indication, e.g. a type name such as boolean, an
-- enumeration type or an integer subtype; the loop parameter has the
-- type of the range
library ieee;
use ieee.std_logic_1164.all;
entity for_loop_type1 is
  port(clk : in std_logic;
       y : out bit_vector(0 to 2);
       n : out integer range 0 to 15);
end;
architecture rtl of for_loop_type1 is
  type color is (red, green, blue);
  subtype warm is color range red to green;
  subtype small is integer range 2 to 4;
begin
  process(clk)
    variable count : integer range 0 to 15;
    variable v : bit_vector(0 to 2);
  begin
    if rising_edge(clk) then
      count := 0;
      v := "000";
      for b in boolean loop
        count := count + 1;
      end loop;
      for c in color loop
        case c is
          when red => v(0) := '1';
          when green => v(1) := '1';
          when blue => v(2) := '1';
        end case;
      end loop;
      for w in warm loop
        count := count + 1;
      end loop;
      for s in small loop
        count := count + s;
      end loop;
      for r in color range green to blue loop
        count := count + 1;
      end loop;
      y <= v;
      n <= count;
    end if;
  end process;
  p1: assert y = "111" or y = "000";
  p2: assert n = 15 or n = 0;
end;
