-- IEEE 1076-2008 5.2.1: a character literal must be in the range of
-- the subtype
entity enum_subtype_character is
end;
architecture rtl of enum_subtype_character is
  type letter is ('a', 'b', 'c', 'A', 'B', 'C');
  subtype lowercase is letter range 'a' to 'c';
  signal s : lowercase := 'B';
begin
end;
