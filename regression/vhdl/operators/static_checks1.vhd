-- The legal counterparts of some static checks:
-- * IEEE 1076-2008 9.2.7: /, rem and mod with a non-zero static divisor
--   are folded;
-- * 12.1: the labels of the sequential statements of a process are
--   distinct within the process, and may repeat in another process;
-- * 9.3.6: the operand of a type conversion has a type of its own: an
--   integer literal is of universal_integer, a qualified expression or
--   an unambiguous enumeration literal has the type given.

entity static_checks1 is
  port(
    clk : in bit;
    a   : in integer range 0 to 15);
end;

architecture rtl of static_checks1 is

  type grapes is (sweet, sour);
  type oranges is (sweet, bitter);

  constant q : integer := 7 / 2;      -- 3
  constant r : integer := 7 rem (-2); -- 1
  constant m : integer := (-7) mod 2; -- 1
  constant n : natural := natural(3);
  constant w : integer range 0 to 7 := integer(q) + 1;

  signal g : grapes := sour;
  signal s : integer range 0 to 15 := 0;

begin

  process(clk)
  begin
    if clk'event and clk = '1' then
      l1: s <= a / 2;
      l2: g <= grapes(grapes'(sweet));
    end if;
  end process;

  process(clk)
  begin
    if clk'event and clk = '1' then
      l1: assert s < 8;
      l2: assert g = sweet or g = grapes(sour);
    end if;
  end process;

  p1: assert q = 3 and r = 1 and m = 1 and n = 3 and w = 4;
  p2: assert s = a / 2 or s = 0 or s < 8;

end;
