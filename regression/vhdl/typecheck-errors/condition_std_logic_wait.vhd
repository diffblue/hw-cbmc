-- IEEE 1076-1993 8.1: the condition of a wait statement "must be of
-- type BOOLEAN". (Legal in IEEE 1076-2008 via the implicit condition
-- operator ?? of 9.2.9, which also applies to std_ulogic.)
library ieee;
use ieee.std_logic_1164.all;
entity condition_std_logic_wait is
  port(a : in std_logic; o : out std_logic);
end;
architecture rtl of condition_std_logic_wait is
begin
  process
  begin
    wait until a; -- illegal: a is a std_logic, not a boolean
    o <= '1';
  end process;
end;
