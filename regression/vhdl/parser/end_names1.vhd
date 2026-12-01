-- The optional name, label or designator after "end" repeats the name
-- of the construct (IEEE 1076-2008 3.2.1, 3.3.1, 4.3, 4.7, 4.8,
-- 5.2.4.1, 5.3.3, 6.8, 10.8, 10.9, 10.10, 11.3, 11.8). Basic identifiers
-- are case insensitive (15.4.2), extended identifiers are not (15.4.3).

package end_names1_pkg is
  type pair_t is record
    first  : bit;
    second : bit;
  end record PAIR_T;
  type distance is range 0 to 1000
    units
      um;
      mm = 1000 um;
    end units distance;
  function "+" (a, b : pair_t) return pair_t;
  function max(a, b : integer) return integer;
  procedure swap(variable a, b : inout integer);
end package End_Names1_Pkg;

package body end_names1_pkg is
  function "+" (a, b : pair_t) return pair_t is
  begin
    return a;
  end function "+";

  function max(a, b : integer) return integer is
  begin
    if a > b then
      return a;
    else
      return b;
    end if;
  end function MAX;

  procedure swap(variable a, b : inout integer) is
    variable t : integer;
  begin
    t := a;
    a := b;
    b := t;
  end procedure swap;
end package body end_names1_pkg;

use work.end_names1_pkg.all;

entity end_names1 is
  port(clk : in bit; a : in bit_vector(3 downto 0); o : out bit);
end entity END_NAMES1;

architecture rtl of end_names1 is
  component sub is
    port(i : in bit; o : out bit);
  end component SUB;
  signal s : bit_vector(3 downto 0);
begin

  g0: for i in 0 to 3 generate
    u: sub port map(i => a(i), o => s(i));
  end generate G0;

  g1: if true generate
    o <= s(0);
  end generate g1;

  \My Process\: process(clk)
    variable v : bit;
    variable count : natural range 0 to 3 := 0;
  begin
    if clk'event and clk = '1' then
      L1: if a(0) = '1' then
        v := '1';
      else
        v := '0';
      end if l1;

      l2: case a(1 downto 0) is
        when "00" => v := '0';
        when others => v := '1';
      end case L2;

      l3: for i in 1 to 3 loop
        v := v or a(i);
      end loop l3;

      l4: while count < 3 loop
        count := count + 1;
      end loop L4;

      l5: loop
        exit l5;
      end loop l5;
    end if;
  end process \My Process\;

end architecture RTL;
