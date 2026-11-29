-- IEEE 1076-2008 8.3: a selected name whose prefix denotes a library
-- or a package: work.pk.t, pk.k, ieee.std_logic_1164.std_logic. No use
-- clause is needed for these.
library ieee;
use ieee.std_logic_1164.all;
package pk is
  type t is (a, b);
  constant k : integer := 1;
  subtype word is std_logic_vector(7 downto 0);
  constant zero : word := (others => '0');
end;
library ieee;
entity selected_name1 is
  port(clk : in ieee.std_logic_1164.std_logic;
       o : out std.standard.integer;
       w : out work.pk.word);
end;
architecture rtl of selected_name1 is
  signal s : work.pk.t := pk.a;
  signal i : integer range 0 to work.pk.word'length := work.pk.k;
begin
  o <= pk.k + work.pk.zero'length;
  w <= work.pk.zero;
  p1: assert s = work.pk.a;
  p2: assert i = 1;
end;
